module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Linglong Yuan, "Kingman's model with random mutation probabilities: convergence and
condensation I", arXiv:2001.07033 (2020-01-20), https://arxiv.org/abs/2001.07033. Original
paper copyright (c) 2020 Linglong Yuan, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2001_07033.DeterministicKingman

import TauCeti.MeasureTheory.Measure.Dirac
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic

/-!
# Equilibrium Fixed Points and Quenched Limits in Kingman's Deterministic Model

This module establishes the fixed-point invariance of the subcritical/critical and supercritical
equilibrium laws `\mathcal{K}` in Kingman's deterministic model (`Theorem 1` of
Linglong Yuan, *Kingman's model with random mutation probabilities: convergence and
condensation I*, `arXiv:2001.07033`, Section 2.2) and identifies the constant-`b` quenched limit
`\mathcal{G}_{0, h}` with `\mathcal{K}`:

- `kingmanStep_kingmanSubcriticalLaw`: fixed-point invariance of `kingmanSubcriticalLaw b Q θ`
  under `kingmanStep b Q`.
- `kingmanStep_kingmanSupercriticalLaw`: fixed-point invariance of `kingmanSupercriticalLaw b Q h`
  under `kingmanStep b Q`.
- `quenchedLimit_const_eq_kingmanSubcriticalLaw`: identification `\mathcal{G}_{0, h} =
  \mathcal{K}` in the subcritical/critical regime `\int (1 - x/h)^{-1} Q(dx) \ge b^{-1}`.
- `quenchedLimit_const_eq_kingmanSupercriticalLaw`: identification `\mathcal{G}_{0, h} =
  \mathcal{K}` in the supercritical/condensation regime `\int (1 - x/h)^{-1} Q(dx) < b^{-1}`.

## Main declarations

- `Papers.arxiv_2001_07033.kingmanStep_kingmanSubcriticalLaw`
- `Papers.arxiv_2001_07033.kingmanStep_kingmanSupercriticalLaw`
- `Papers.arxiv_2001_07033.quenchedLimit_const_eq_kingmanSubcriticalLaw`
- `Papers.arxiv_2001_07033.quenchedLimit_const_eq_kingmanSupercriticalLaw`

## Source correspondence

- Section 2.2 (`Theorem 1`): `kingmanStep_kingmanSubcriticalLaw`,
  `kingmanStep_kingmanSupercriticalLaw`, `quenchedLimit_const_eq_kingmanSubcriticalLaw`,
  `quenchedLimit_const_eq_kingmanSupercriticalLaw`.

-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Topology unitInterval
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2001_07033

lemma ne_zero_of_supSupport_le_kingman {Q : FitnessLaw} {h : Fitness}
    (hQ0 : Q ≠ diracLaw 0) (hQh : supSupport Q ≤ h) : h ≠ 0 :=
  fun hh0 ↦ hQ0 ((supSupport_eq_zero_iff Q).mp (le_antisymm (hh0 ▸ hQh) bot_le))

private lemma kingman_pos_consts {b : Fitness} {Q : FitnessLaw} {h : Fitness}
    (hb0 : 0 < b) (hb1 : b < 1) (hQ0 : Q ≠ diracLaw 0) (hQh : supSupport Q ≤ h) :
    0 < (b : ℝ) ∧ 0 < 1 - (b : ℝ) ∧ 0 < (h : ℝ) :=
  ⟨unitInterval.coe_pos.mpr hb0,
   sub_pos.mpr (unitInterval.coe_lt_one.mpr hb1),
   unitInterval.coe_pos.mpr
     (unitInterval.pos_iff_ne_zero.mpr (ne_zero_of_supSupport_le_kingman hQ0 hQh))⟩

lemma measure_Iic_eq_one_kingman {u : FitnessLaw} {h : Fitness}
    (hu : supSupport u ≤ h) : (u : Measure Fitness) (Set.Iic h) = 1 := by
  have hall := measure_add_measure_compl (s := Set.Iic h) measurableSet_Iic
    (μ := (u : Measure Fitness))
  rwa [Set.compl_Iic, supSupport_le_iff.mp hu, add_zero, measure_univ] at hall

lemma supSupport_forwardSeq_const_le {b : Fitness} {Q P₀ : FitnessLaw} {h : Fitness}
    (hb1 : b < 1) (hQh : supSupport Q ≤ h) (hP₀ : supSupport P₀ ≤ h) (n : ℕ) :
    supSupport (forwardSeq (fun _ ↦ b) Q P₀ n) ≤ h := by
  induction n with
  | zero => exact hP₀
  | succ n ih =>
    rw [forwardSeq_succ, supSupport_kingmanStep b Q _ hb1]
    split_ifs
    · exact ih
    · exact max_le ih hQh

lemma compLtOrder_diracLaw_self (h : Fitness) (u : FitnessLaw) :
    CompLtOrder h (diracLaw h : Measure Fitness) (u : Measure Fitness) := by
  intro A hA hAIio
  rw [coe_diracLaw, Measure.dirac_apply' _ hA,
    Set.indicator_of_notMem fun hhA ↦ lt_irrefl h (hAIio hhA)]
  exact bot_le

private lemma setLIntegral_withDensity_mul {μ : Measure Fitness} {w f : Fitness → ℝ≥0∞}
    (hw : Measurable w) (hf : Measurable f) {A : Set Fitness} (hA : MeasurableSet A) :
    ∫⁻ x in A, f x ∂(μ.withDensity w) = ∫⁻ x in A, w x * f x ∂μ := by
  rw [← lintegral_indicator hA,
    lintegral_withDensity_eq_lintegral_mul μ hw (hf.indicator hA)]
  have hfn : w * A.indicator f = A.indicator (fun x ↦ w x * f x) := by
    ext x
    by_cases hx : x ∈ A <;> simp [hx]
  rw [hfn]
  exact lintegral_indicator hA (fun x ↦ w x * f x)

private lemma withDensity_dirac_fitness (a : Fitness) {f : Fitness → ℝ≥0∞} (hf : Measurable f) :
    (Measure.dirac a).withDensity f = f a • Measure.dirac a := by
  classical
  ext s hs
  rw [withDensity_apply _ hs, setLIntegral_dirac' hf hs, smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ hs]
  by_cases ha : a ∈ s <;> simp [ha]

/-! ### Fixed-point invariance of `\mathcal{K}` under `kingmanStep b Q` -/

/-- In the subcritical/critical regime, `kingmanSubcriticalLaw b Q θ` is a fixed point of
`kingmanStep b Q`. -/
theorem kingmanStep_kingmanSubcriticalLaw {b : Fitness} {Q : FitnessLaw} {h : Fitness} {θ : ℝ}
    (hb0 : 0 < b) (hb1 : b < 1) (hQ0 : Q ≠ diracLaw 0) (hQh : supSupport Q ≤ h)
    (hθ_ge : (1 - (b : ℝ)) * (h : ℝ) ≤ θ) (hθ_eq : kingmanThetaIntegral b Q θ = 1) :
    kingmanStep b Q (kingmanSubcriticalLaw b Q θ) = kingmanSubcriticalLaw b Q θ := by
  obtain ⟨hb_pos, h1b_pos, hh_pos⟩ := kingman_pos_consts hb0 hb1 hQ0 hQh
  have hθ_pos : 0 < θ := lt_of_lt_of_le (mul_pos h1b_pos hh_pos) hθ_ge
  have hmean : meanFitness (kingmanSubcriticalLaw b Q θ) = θ :=
    meanFitness_kingmanSubcriticalLaw hb0 hb1 hQ0 hQh hθ_ge hθ_eq
  have hmean_pos : 0 < meanFitness (kingmanSubcriticalLaw b Q θ) := by rw [hmean]; exact hθ_pos
  let w : Fitness → ℝ≥0∞ := fun x ↦
    ENNReal.ofReal ((b : ℝ) * θ / (θ - (1 - (b : ℝ)) * (x : ℝ)))
  have hw_meas : Measurable w := ENNReal.measurable_ofReal.comp
    (measurable_const.div (measurable_const.sub (measurable_const.mul measurable_coe_fitness)))
  have hcoe : (kingmanSubcriticalLaw b Q θ : Measure Fitness) =
      (Q : Measure Fitness).withDensity w :=
    coe_kingmanSubcriticalLaw hb0 hb1 hQ0 hQh hθ_ge hθ_eq
  have hae_den : ∀ᵐ (x : Fitness) ∂(Q : Measure Fitness),
      0 < θ - (1 - (b : ℝ)) * (x : ℝ) := by
    rcases eq_or_lt_of_le hθ_ge with rfl | hθ_gt
    · have hfin : kingmanCriticalIntegral Q h < ⊤ := by
        have h1 := hθ_eq
        rw [kingmanThetaIntegral_boundary hb0 hb1 hQ0 hQh] at h1
        have hlt_top : ENNReal.ofReal (b : ℝ) * kingmanCriticalIntegral Q h < ⊤ :=
          h1 ▸ ENNReal.one_lt_top
        rw [ENNReal.mul_lt_top_iff] at hlt_top
        rcases hlt_top with ⟨_, h2⟩ | h0 | h0
        · exact h2
        · exact absurd h0 (ENNReal.ofReal_pos.mpr hb_pos).ne'
        · simp [h0]
      have hae_lt := (ae_lt_of_kingmanCriticalIntegral_lt_top hQ0 hQh hfin).2
      filter_upwards [hae_lt] with x hxh
      have hxlt : (x : ℝ) < (h : ℝ) := Subtype.coe_lt_coe.mpr hxh
      nlinarith
    · have hae_le : ∀ᵐ (x : Fitness) ∂(Q : Measure Fitness), x ≤ h := by
        rw [ae_iff]
        have heq : {x : Fitness | ¬ x ≤ h} = Set.Ioi h := by ext x; exact not_le
        rw [heq]; exact supSupport_le_iff.mp hQh
      filter_upwards [hae_le] with x hxh
      have hxle : (x : ℝ) ≤ (h : ℝ) := Subtype.coe_le_coe.mpr hxh
      nlinarith
  apply ProbabilityMeasure.toMeasure_injective
  rw [coe_kingmanStep, coe_sizeBiased_eq_withDensity hmean_pos, hmean, hcoe]
  ext A hA
  rw [_root_.add_apply, _root_.smul_apply, _root_.smul_apply, smul_eq_mul, smul_eq_mul,
    withDensity_apply _ hA, withDensity_apply _ hA,
    setLIntegral_withDensity_mul hw_meas
      (f := fun x : Fitness ↦ ENNReal.ofReal ((x : ℝ) / θ))
      (ENNReal.measurable_ofReal.comp (measurable_coe_fitness.div_const θ)) hA,
    ← lintegral_const_mul (f := fun x : Fitness ↦ w x * ENNReal.ofReal ((x : ℝ) / θ))
      (ENNReal.ofReal (1 - (b : ℝ)))
      (hw_meas.mul (ENNReal.measurable_ofReal.comp (measurable_coe_fitness.div_const θ))),
    ← setLIntegral_const,
    ← lintegral_add_left
      (f := fun x : Fitness ↦
        ENNReal.ofReal (1 - (b : ℝ)) * (w x * ENNReal.ofReal ((x : ℝ) / θ)))
      (measurable_const.mul
        (hw_meas.mul (ENNReal.measurable_ofReal.comp (measurable_coe_fitness.div_const θ))))]
  refine lintegral_congr_ae ((ae_restrict_iff' hA).mpr (hae_den.mono fun x hden_pos _ ↦ ?_))
  have halg :
      (1 - (b : ℝ)) * (((b : ℝ) * θ / (θ - (1 - (b : ℝ)) * (x : ℝ))) * ((x : ℝ) / θ)) +
        (b : ℝ) =
      (b : ℝ) * θ / (θ - (1 - (b : ℝ)) * (x : ℝ)) := by
    field_simp [hθ_pos.ne', hden_pos.ne']
    ring
  dsimp only [w]
  rw [← ENNReal.ofReal_mul (div_nonneg (mul_nonneg hb_pos.le hθ_pos.le) hden_pos.le),
    ← ENNReal.ofReal_mul h1b_pos.le,
    ← ENNReal.ofReal_add
      (mul_nonneg h1b_pos.le (mul_nonneg (div_nonneg (mul_nonneg hb_pos.le hθ_pos.le) hden_pos.le)
        (div_nonneg x.2.1 hθ_pos.le)))
      hb_pos.le,
    halg]

/-- In the supercritical/condensation regime, `kingmanSupercriticalLaw b Q h` is a fixed point of
`kingmanStep b Q`. -/
theorem kingmanStep_kingmanSupercriticalLaw {b : Fitness} {Q : FitnessLaw} {h : Fitness}
    (hb0 : 0 < b) (hb1 : b < 1) (hQ0 : Q ≠ diracLaw 0) (hQh : supSupport Q ≤ h)
    (hcrit : kingmanCriticalIntegral Q h < (ENNReal.ofReal (b : ℝ))⁻¹) :
    kingmanStep b Q (kingmanSupercriticalLaw b Q h) = kingmanSupercriticalLaw b Q h := by
  obtain ⟨hb_pos, h1b_pos, hh_pos⟩ := kingman_pos_consts hb0 hb1 hQ0 hQh
  have hm_pos : 0 < (1 - (b : ℝ)) * (h : ℝ) := mul_pos h1b_pos hh_pos
  have hmean : meanFitness (kingmanSupercriticalLaw b Q h) = (1 - (b : ℝ)) * (h : ℝ) :=
    meanFitness_kingmanSupercriticalLaw hb0 hQ0 hQh hcrit
  have hmean_pos : 0 < meanFitness (kingmanSupercriticalLaw b Q h) := by rw [hmean]; exact hm_pos
  have hae_lt : ∀ᵐ (x : Fitness) ∂(Q : Measure Fitness), x < h :=
    (ae_lt_of_kingmanCriticalIntegral_lt_top hQ0 hQh
      (lt_trans hcrit (ENNReal.inv_lt_top.mpr (ENNReal.ofReal_pos.mpr hb_pos)))).2
  let w : Fitness → ℝ≥0∞ := fun x ↦
    ENNReal.ofReal ((b : ℝ) / (1 - (x : ℝ) / (h : ℝ)))
  have hw_meas : Measurable w := ENNReal.measurable_ofReal.comp
    (measurable_const.div (measurable_const.sub (measurable_coe_fitness.div_const (h : ℝ))))
  have hwd_univ : ((Q : Measure Fitness).withDensity w) Set.univ ≤ 1 := by
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
    have hcongr :
        ∫⁻ x : Fitness, w x ∂(Q : Measure Fitness) =
        ENNReal.ofReal (b : ℝ) * kingmanCriticalIntegral Q h := by
      rw [kingmanCriticalIntegral_def, ← lintegral_const_mul
        (f := fun x : Fitness ↦ (ENNReal.ofReal (1 - (x : ℝ) / (h : ℝ)))⁻¹)
        (ENNReal.ofReal (b : ℝ))
        (ENNReal.measurable_ofReal.comp
          (measurable_const.sub (measurable_coe_fitness.div_const (h : ℝ)))).inv]
      refine lintegral_congr_ae (hae_lt.mono fun x hxh ↦ ?_)
      have h1x_pos : 0 < 1 - (x : ℝ) / (h : ℝ) := by
        rw [sub_pos, div_lt_one hh_pos]; exact Subtype.coe_lt_coe.mpr hxh
      dsimp only [w]
      rw [div_eq_mul_inv, ENNReal.ofReal_mul hb_pos.le, ENNReal.ofReal_inv_of_pos h1x_pos]
    rw [hcongr]
    exact (mul_le_mul_right hcrit.le (ENNReal.ofReal (b : ℝ))).trans_eq
      (ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hb_pos).ne' ENNReal.ofReal_ne_top)
  have hcoe : (kingmanSupercriticalLaw b Q h : Measure Fitness) =
      (Q : Measure Fitness).withDensity w +
        (1 - ((Q : Measure Fitness).withDensity w) Set.univ) • Measure.dirac h := by
    rw [kingmanSupercriticalLaw_def]
    exact congrArg ProbabilityMeasure.toMeasure (dite_eq_left_of_eq_true (eq_true hwd_univ))
  apply ProbabilityMeasure.toMeasure_injective
  rw [coe_kingmanStep, coe_sizeBiased_eq_withDensity hmean_pos, hmean, hcoe]
  rw [withDensity_add_measure, withDensity_smul_measure,
    withDensity_dirac_fitness h
      (f := fun x : Fitness ↦ ENNReal.ofReal ((x : ℝ) / ((1 - (b : ℝ)) * (h : ℝ))))
      (ENNReal.measurable_ofReal.comp (measurable_coe_fitness.div_const _)),
    smul_add, smul_smul, smul_smul]
  have hdirac_coeff :
      ENNReal.ofReal (1 - (b : ℝ)) *
          ((1 - ((Q : Measure Fitness).withDensity w) Set.univ) *
            ENNReal.ofReal ((h : ℝ) / ((1 - (b : ℝ)) * (h : ℝ)))) =
        1 - ((Q : Measure Fitness).withDensity w) Set.univ := by
    have hratio : ENNReal.ofReal ((h : ℝ) / ((1 - (b : ℝ)) * (h : ℝ))) =
        (ENNReal.ofReal (1 - (b : ℝ)))⁻¹ := by
      have : (h : ℝ) / ((1 - (b : ℝ)) * (h : ℝ)) = (1 - (b : ℝ))⁻¹ := by
        field_simp [h1b_pos.ne', hh_pos.ne']
      rw [this, ENNReal.ofReal_inv_of_pos h1b_pos]
    rw [hratio, ← mul_assoc, mul_comm (ENNReal.ofReal (1 - (b : ℝ))), mul_assoc,
      ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr h1b_pos).ne' ENNReal.ofReal_ne_top,
      mul_one]
  rw [mul_assoc (ENNReal.ofReal (1 - (b : ℝ))), hdirac_coeff,
    add_right_comm,
    add_comm _ ((1 - ((Q : Measure Fitness).withDensity w) Set.univ) • Measure.dirac h),
    add_comm ((Q : Measure Fitness).withDensity w)]
  congr 1
  ext A hA
  rw [_root_.add_apply, _root_.smul_apply, _root_.smul_apply, smul_eq_mul, smul_eq_mul,
    withDensity_apply _ hA, withDensity_apply _ hA,
    setLIntegral_withDensity_mul hw_meas
      (f := fun x : Fitness ↦ ENNReal.ofReal ((x : ℝ) / ((1 - (b : ℝ)) * (h : ℝ))))
      (ENNReal.measurable_ofReal.comp (measurable_coe_fitness.div_const _)) hA,
    ← lintegral_const_mul
      (f := fun x : Fitness ↦
        w x * ENNReal.ofReal ((x : ℝ) / ((1 - (b : ℝ)) * (h : ℝ))))
      (ENNReal.ofReal (1 - (b : ℝ)))
      (hw_meas.mul (ENNReal.measurable_ofReal.comp (measurable_coe_fitness.div_const _))),
    ← setLIntegral_const,
    ← lintegral_add_left
      (f := fun x : Fitness ↦
        ENNReal.ofReal (1 - (b : ℝ)) *
          (w x * ENNReal.ofReal ((x : ℝ) / ((1 - (b : ℝ)) * (h : ℝ)))))
      (measurable_const.mul
        (hw_meas.mul (ENNReal.measurable_ofReal.comp (measurable_coe_fitness.div_const _))))]
  refine lintegral_congr_ae ((ae_restrict_iff' hA).mpr (hae_lt.mono fun x hxh _ ↦ ?_))
  have h1x_pos : 0 < 1 - (x : ℝ) / (h : ℝ) := by
    rw [sub_pos, div_lt_one hh_pos]; exact Subtype.coe_lt_coe.mpr hxh
  have halg :
      (1 - (b : ℝ)) * (((b : ℝ) / (1 - (x : ℝ) / (h : ℝ))) *
        ((x : ℝ) / ((1 - (b : ℝ)) * (h : ℝ)))) +
        (b : ℝ) =
      (b : ℝ) / (1 - (x : ℝ) / (h : ℝ)) := by
    have hne : (h : ℝ) - (x : ℝ) ≠ 0 := sub_ne_zero.mpr (Subtype.coe_lt_coe.mpr hxh).ne'
    have hsub : 1 - (x : ℝ) / (h : ℝ) = ((h : ℝ) - (x : ℝ)) / (h : ℝ) := one_sub_div hh_pos.ne'
    rw [hsub]
    field_simp [h1b_pos.ne', hh_pos.ne', hne]
    linarith
  dsimp only [w]
  rw [← ENNReal.ofReal_mul (div_nonneg hb_pos.le h1x_pos.le),
    ← ENNReal.ofReal_mul h1b_pos.le,
    ← ENNReal.ofReal_add
      (mul_nonneg h1b_pos.le (mul_nonneg (div_nonneg hb_pos.le h1x_pos.le)
        (div_nonneg x.2.1 hm_pos.le)))
      hb_pos.le,
    halg]

/-! ### Monotonicity of `kingmanStep` under `CompLtOrder` and identification of `\mathcal{G}_{0, h}`
-/

lemma kingmanStep_compLtOrder_of_pos {b : Fitness} {Q P P' : FitnessLaw} {h : Fitness}
    (hQ0 : Q ≠ diracLaw 0) (hQh : supSupport Q ≤ h) (hP : supSupport P ≤ h)
    (hcomp : CompLtOrder h (P' : Measure Fitness) (P : Measure Fitness)) :
    CompLtOrder h (kingmanStep b Q P' : Measure Fitness)
      (kingmanStep b Q P : Measure Fitness) := by
  have hmean_le : meanFitness P ≤ meanFitness P' := (hcomp.stochOrder hP).meanFitness_le
  by_cases hmP : meanFitness P = 0
  · have hP0 : P = diracLaw 0 := (meanFitness_eq_zero_iff P).mp hmP
    subst hP0
    have hP'_Ioo : (P' : Measure Fitness) (Set.Ioo 0 h) = 0 := by
      have hh0 : (0 : Fitness) < h :=
        unitInterval.pos_iff_ne_zero.mpr (ne_zero_of_supSupport_le_kingman hQ0 hQh)
      have hle := hcomp (Set.Ioo 0 h) measurableSet_Ioo (fun _ hx ↦ hx.2)
      rw [coe_diracLaw, Measure.dirac_apply' _ measurableSet_Ioo,
        Set.indicator_of_notMem fun h0 : (0 : Fitness) ∈ Set.Ioo 0 h ↦ lt_irrefl 0 h0.1] at hle
      exact le_antisymm hle bot_le
    intro A hA hAIio
    rw [coe_kingmanStep, coe_kingmanStep, _root_.add_apply, _root_.add_apply,
      _root_.smul_apply, _root_.smul_apply, smul_eq_mul, smul_eq_mul, sizeBiased_diracLaw_zero]
    refine add_le_add (mul_le_mul_right ?_ _) le_rfl
    by_cases hmP' : meanFitness P' = 0
    · rw [(meanFitness_eq_zero_iff P').mp hmP', sizeBiased_diracLaw_zero]
      exact le_rfl
    · have hmP'_pos : 0 < meanFitness P' := lt_of_le_of_ne (meanFitness_nonneg P') (Ne.symm hmP')
      change (sizeBiased P' : Measure Fitness) A ≤ (diracLaw 0 : Measure Fitness) A
      rw [coe_sizeBiased_apply hmP'_pos hA]
      have hsub : A ⊆ {0} ∪ Set.Ioo 0 h := fun x hx ↦ by
        rcases eq_or_lt_of_le (unitInterval.nonneg x) with hx0 | hxpos
        · exact Or.inl (Subtype.ext hx0.symm)
        · exact Or.inr ⟨hxpos, hAIio hx⟩
      have hlin0 : ∫⁻ x in A, ENNReal.ofReal (x : ℝ) ∂(P' : Measure Fitness) = 0 := by
        refine le_antisymm ?_ bot_le
        calc ∫⁻ x in A, ENNReal.ofReal (x : ℝ) ∂(P' : Measure Fitness)
            ≤ ∫⁻ x in ({0} ∪ Set.Ioo 0 h), ENNReal.ofReal (x : ℝ) ∂(P' : Measure Fitness) :=
              lintegral_mono_set hsub
          _ ≤ (∫⁻ x in ({0} : Set Fitness), ENNReal.ofReal (x : ℝ) ∂(P' : Measure Fitness)) +
                ∫⁻ x in Set.Ioo 0 h, ENNReal.ofReal (x : ℝ) ∂(P' : Measure Fitness) :=
              lintegral_union_le _ _ _
          _ = 0 := by
              rw [lintegral_singleton]
              change ENNReal.ofReal (0 : ℝ) * (P' : Measure Fitness) {0} +
                ∫⁻ x in Set.Ioo 0 h, ENNReal.ofReal (x : ℝ) ∂(P' : Measure Fitness) = 0
              rw [ENNReal.ofReal_zero, zero_mul, setLIntegral_measure_zero _ _ hP'_Ioo, add_zero]
      rw [hlin0, mul_zero]
      exact bot_le
  · have hmP_pos : 0 < meanFitness P := lt_of_le_of_ne (meanFitness_nonneg P) (Ne.symm hmP)
    exact hcomp.kingmanStep b hP hmP_pos

lemma forwardSeq_const_compLtOrder {b : Fitness} {Q P P' : FitnessLaw} {h : Fitness}
    (hb1 : b < 1) (hQ0 : Q ≠ diracLaw 0) (hQh : supSupport Q ≤ h)
    (hP : supSupport P ≤ h) (hcomp : CompLtOrder h (P' : Measure Fitness) (P : Measure Fitness))
    (n : ℕ) :
    CompLtOrder h
      (forwardSeq (fun _ ↦ b) Q P' n : Measure Fitness)
      (forwardSeq (fun _ ↦ b) Q P n : Measure Fitness) := by
  induction n with
  | zero => exact hcomp
  | succ n ih =>
    rw [forwardSeq_succ, forwardSeq_succ]
    exact kingmanStep_compLtOrder_of_pos hQ0 hQh
      (supSupport_forwardSeq_const_le hb1 hQh hP n) ih

/-! ### Identification of the constant-`b` quenched limit `\mathcal{G}_{0, h}` -/

lemma quenchedLimit_const_fixed {b : Fitness} {Q : FitnessLaw} {h : Fitness}
    (hb1 : b < 1) (hQ0 : Q ≠ diracLaw 0) (hQh : supSupport Q ≤ h) :
    kingmanStep b Q (quenchedLimit (fun _ ↦ b) Q h 0) = quenchedLimit (fun _ ↦ b) Q h 0 := by
  have hstep := quenchedLimit_step (fun _ ↦ b) Q h hQ0 hQh (fun _ ↦ hb1) 0
  have hshift := quenchedLimit_shift (fun _ ↦ b) Q h 1
  have hfn : (fun m : ℕ ↦ (fun _ : ℕ ↦ b) (m + 1)) = (fun _ : ℕ ↦ b) := rfl
  rw [hshift, hfn] at hstep
  exact hstep.symm

lemma quenchedLimit_const_eq_kingmanSubcriticalLaw {b : Fitness} {Q : FitnessLaw} {h : Fitness}
    {θ : ℝ} (hb0 : 0 < b) (hb1 : b < 1) (hQ0 : Q ≠ diracLaw 0) (hQh : supSupport Q ≤ h)
    (hθ_ge : (1 - (b : ℝ)) * (h : ℝ) ≤ θ) (hθ_eq : kingmanThetaIntegral b Q θ = 1) :
    quenchedLimit (fun _ ↦ b) Q h 0 = kingmanSubcriticalLaw b Q θ := by
  obtain ⟨hb_pos, h1b_pos, hh_pos⟩ := kingman_pos_consts hb0 hb1 hQ0 hQh
  let G := quenchedLimit (fun _ ↦ b) Q h 0
  let K := kingmanSubcriticalLaw b Q θ
  have hG_spec := quenchedLimit_spec (fun _ ↦ b) Q h hQ0 hQh (fun _ ↦ hb1) 0
  have hG_fix : kingmanStep b Q G = G := quenchedLimit_const_fixed hb1 hQ0 hQh
  have hK_fix : kingmanStep b Q K = K :=
    kingmanStep_kingmanSubcriticalLaw hb0 hb1 hQ0 hQh hθ_ge hθ_eq
  have hK_supp : supSupport K ≤ h := by
    have hcoeK := coe_kingmanSubcriticalLaw hb0 hb1 hQ0 hQh hθ_ge hθ_eq
    rw [supSupport_le_iff, hcoeK, withDensity_apply _ measurableSet_Ioi]
    exact setLIntegral_measure_zero _ _ (supSupport_le_iff.mp hQh)
  have hGK_comp : CompLtOrder h (G : Measure Fitness) (K : Measure Fitness) := by
    intro A hA hAIio
    refine le_of_tendsto_of_tendsto
      (quenchedLimit_tendsto_apply (fun _ ↦ b) Q h hQ0 hQh (fun _ ↦ hb1) 0 hA)
      tendsto_const_nhds ?_
    refine Eventually.of_forall fun n ↦ ?_
    change (backwardSeq (fun _ ↦ b) Q (diracLaw h) n 0 : Measure Fitness) A ≤
      (K : Measure Fitness) A
    rw [← forwardSeq_const_eq_backwardSeq]
    have hKn : forwardSeq (fun _ ↦ b) Q K n = K := by
      induction n with
      | zero => rfl
      | succ n ih => rw [forwardSeq_succ, ih, hK_fix]
    have hcomp_n := forwardSeq_const_compLtOrder hb1 hQ0 hQh hK_supp
      (compLtOrder_diracLaw_self h K) n A hA hAIio
    rwa [hKn] at hcomp_n
  let θ_G : ℝ := meanFitness G
  have hθ_G_ge : θ ≤ θ_G := by
    rw [← meanFitness_kingmanSubcriticalLaw hb0 hb1 hQ0 hQh hθ_ge hθ_eq]
    exact (hGK_comp.stochOrder hK_supp).meanFitness_le
  have hθ_G_pos : 0 < θ_G := lt_of_lt_of_le (lt_of_lt_of_le (mul_pos h1b_pos hh_pos) hθ_ge) hθ_G_ge
  have hcrit_ge : (ENNReal.ofReal (b : ℝ))⁻¹ ≤ kingmanCriticalIntegral Q h := by
    have hbd1 : 1 ≤ kingmanThetaIntegral b Q ((1 - (b : ℝ)) * (h : ℝ)) := by
      rcases eq_or_lt_of_le hθ_ge with h_eq | hgt
      · rw [h_eq, hθ_eq]
      · by_cases hfin : kingmanThetaIntegral b Q ((1 - (b : ℝ)) * (h : ℝ)) < ⊤
        · exact hθ_eq.symm.le.trans
            (kingmanThetaIntegral_strictAnti hb0 hb1 hQ0 hQh le_rfl hgt hfin).le
        · rw [not_lt, top_le_iff] at hfin
          rw [hfin]
          exact le_top
    rw [kingmanThetaIntegral_boundary hb0 hb1 hQ0 hQh] at hbd1
    calc (ENNReal.ofReal (b : ℝ))⁻¹
        = (ENNReal.ofReal (b : ℝ))⁻¹ * 1 := (mul_one _).symm
      _ ≤ (ENNReal.ofReal (b : ℝ))⁻¹ *
            (ENNReal.ofReal (b : ℝ) * kingmanCriticalIntegral Q h) := mul_le_mul_right hbd1 _
      _ = kingmanCriticalIntegral Q h := by
            rw [← mul_assoc, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hb_pos).ne'
              ENNReal.ofReal_ne_top, one_mul]
  have hG_sing_zero_of_eq : θ_G = (1 - (b : ℝ)) * (h : ℝ) → (G : Measure Fitness) {h} = 0 := by
    intro hθ_eq_bd
    by_contra hG_atom_ne
    have hQ_atom : (Q : Measure Fitness) {h} = 0 := by
      have hsing := congrArg (fun u : FitnessLaw ↦ (u : Measure Fitness) {h}) hG_fix
      rw [coe_kingmanStep, _root_.add_apply, _root_.smul_apply, _root_.smul_apply,
        smul_eq_mul, smul_eq_mul, coe_sizeBiased_apply (by change 0 < θ_G; exact hθ_G_pos)
          (measurableSet_singleton h), lintegral_singleton] at hsing
      change (ENNReal.ofReal (1 - (b : ℝ)) * ((ENNReal.ofReal θ_G)⁻¹ *
        (ENNReal.ofReal (h : ℝ) * (G : Measure Fitness) {h})) +
        ENNReal.ofReal (b : ℝ) * (Q : Measure Fitness) {h}) = (G : Measure Fitness) {h} at hsing
      have hcoeff1 : ENNReal.ofReal (1 - (b : ℝ)) *
          ((ENNReal.ofReal θ_G)⁻¹ * ENNReal.ofReal (h : ℝ)) = 1 := by
        rw [hθ_eq_bd, ENNReal.ofReal_mul h1b_pos.le,
          ENNReal.mul_inv (Or.inl (ENNReal.ofReal_pos.mpr h1b_pos).ne')
            (Or.inl ENNReal.ofReal_ne_top),
          ← mul_assoc, ← mul_assoc,
          ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr h1b_pos).ne' ENNReal.ofReal_ne_top,
          one_mul, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hh_pos).ne' ENNReal.ofReal_ne_top]
      rw [← mul_assoc (ENNReal.ofReal θ_G)⁻¹,
        ← mul_assoc (ENNReal.ofReal (1 - (b : ℝ))), hcoeff1, one_mul] at hsing
      have hQ_zero := (ENNReal.add_right_inj (measure_ne_top (G : Measure Fitness) {h})).mp
        (hsing.trans (add_zero _).symm)
      rcases mul_eq_zero.mp hQ_zero with hb0' | hQ0'
      · exact absurd hb0' (ENNReal.ofReal_pos.mpr hb_pos).ne'
      · exact hQ0'
    have hmean_G_eq : meanFitness G = (1 - (b : ℝ)) * (h : ℝ) := hθ_eq_bd
    let r_sub : Fitness → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (1 - (x : ℝ) / (h : ℝ))
    have hr_sub_meas : Measurable r_sub := ENNReal.measurable_ofReal.comp
      (measurable_const.sub (measurable_coe_fitness.div_const _))
    have hwd_sub_Iio : ∀ B : Set Fitness, MeasurableSet B → B ⊆ Set.Iio h →
        ((G : Measure Fitness).withDensity r_sub) B =
          ENNReal.ofReal (b : ℝ) * (Q : Measure Fitness) B := by
      intro B hB hBIio
      rw [withDensity_apply _ hB]
      have hG_B := congrArg (fun u : FitnessLaw ↦ (u : Measure Fitness) B) hG_fix
      rw [coe_kingmanStep, _root_.add_apply, _root_.smul_apply, _root_.smul_apply,
        smul_eq_mul, smul_eq_mul,
        coe_sizeBiased_apply (by change 0 < θ_G; exact hθ_G_pos) hB, hmean_G_eq] at hG_B
      have hsum_B : ∫⁻ x in B, (ENNReal.ofReal ((x : ℝ) / (h : ℝ)) + r_sub x)
          ∂(G : Measure Fitness) = (G : Measure Fitness) B := by
        have hfn : (fun x : Fitness ↦ ENNReal.ofReal ((x : ℝ) / (h : ℝ)) + r_sub x) =ᵐ[
            (G : Measure Fitness).restrict B] fun _ ↦ 1 := by
          filter_upwards [ae_restrict_mem hB] with x hxB
          have hxlt : (x : ℝ) < (h : ℝ) := Subtype.coe_lt_coe.mpr (hBIio hxB)
          dsimp only [r_sub]
          rw [← ENNReal.ofReal_add (div_nonneg x.2.1 hh_pos.le)
            (sub_nonneg.mpr ((div_le_one hh_pos).mpr hxlt.le)),
            add_sub_cancel, ENNReal.ofReal_one]
        rw [lintegral_congr_ae hfn, setLIntegral_one]
      rw [lintegral_add_left (f := fun x : Fitness ↦ ENNReal.ofReal ((x : ℝ) / (h : ℝ)))
        (ENNReal.measurable_ofReal.comp (measurable_coe_fitness.div_const _))] at hsum_B
      have htermB :
          ∫⁻ x in B, ENNReal.ofReal ((x : ℝ) / (h : ℝ)) ∂(G : Measure Fitness) =
          ENNReal.ofReal (1 - (b : ℝ)) * ((ENNReal.ofReal ((1 - (b : ℝ)) * (h : ℝ)))⁻¹ *
            ∫⁻ x in B, ENNReal.ofReal (x : ℝ) ∂(G : Measure Fitness)) := by
        have hc : ENNReal.ofReal (1 - (b : ℝ)) * (ENNReal.ofReal ((1 - (b : ℝ)) * (h : ℝ)))⁻¹ =
            (ENNReal.ofReal (h : ℝ))⁻¹ := by
          rw [ENNReal.ofReal_mul h1b_pos.le,
            ENNReal.mul_inv (Or.inl (ENNReal.ofReal_pos.mpr h1b_pos).ne')
              (Or.inl ENNReal.ofReal_ne_top),
            ← mul_assoc,
            ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr h1b_pos).ne' ENNReal.ofReal_ne_top,
            one_mul]
        rw [← mul_assoc, hc, ← lintegral_const_mul
          (f := fun x : Fitness ↦ ENNReal.ofReal (x : ℝ)) _
          (ENNReal.measurable_ofReal.comp measurable_coe_fitness)]
        refine lintegral_congr_ae (Eventually.of_forall fun x ↦ ?_)
        dsimp only
        rw [← ENNReal.ofReal_inv_of_pos hh_pos, ← ENNReal.ofReal_mul (inv_nonneg.mpr hh_pos.le),
          div_eq_inv_mul]
      rw [htermB] at hsum_B
      have hfinB : ENNReal.ofReal (1 - (b : ℝ)) * ((ENNReal.ofReal ((1 - (b : ℝ)) * (h : ℝ)))⁻¹ *
          ∫⁻ x in B, ENNReal.ofReal (x : ℝ) ∂(G : Measure Fitness)) ≠ ⊤ := by
        rw [← htermB]
        exact ((setLIntegral_mono measurable_const fun x hxB ↦
          ENNReal.ofReal_le_one.mpr ((div_le_one hh_pos).mpr
            (Subtype.coe_lt_coe.mpr (hBIio hxB)).le)).trans_eq
          (setLIntegral_one B)).trans_lt (measure_lt_top _ _) |>.ne
      exact (ENNReal.add_right_inj hfinB).mp (hsum_B.trans hG_B.symm)
    have hwd_sub_restr : ((G : Measure Fitness).withDensity r_sub).restrict (Set.Iio h) =
        (ENNReal.ofReal (b : ℝ) • (Q : Measure Fitness)).restrict (Set.Iio h) := by
      ext B hB
      rw [Measure.restrict_apply hB, Measure.restrict_apply hB, smul_apply, smul_eq_mul]
      exact hwd_sub_Iio (B ∩ Set.Iio h) (hB.inter measurableSet_Iio) Set.inter_subset_right
    have hmul_r_sub : ∀ᵐ (x : Fitness) ∂((G : Measure Fitness).restrict (Set.Iio h)),
        r_sub x * (r_sub x)⁻¹ = 1 := by
      filter_upwards [ae_restrict_mem measurableSet_Iio] with x hx
      have hxlt : (x : ℝ) < (h : ℝ) := Subtype.coe_lt_coe.mpr hx
      have hr_pos : 0 < 1 - (x : ℝ) / (h : ℝ) := by rw [sub_pos, div_lt_one hh_pos]; exact hxlt
      dsimp only [r_sub]
      exact ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hr_pos).ne' ENNReal.ofReal_ne_top
    have hG_Iio_ge1 : 1 ≤ (G : Measure Fitness) (Set.Iio h) := by
      have hG_Iio_eq : (G : Measure Fitness) (Set.Iio h) =
          ENNReal.ofReal (b : ℝ) * kingmanCriticalIntegral Q h := by
        calc (G : Measure Fitness) (Set.Iio h)
            = ∫⁻ x in Set.Iio h, r_sub x * (r_sub x)⁻¹ ∂(G : Measure Fitness) := by
                rw [← setLIntegral_one]
                exact (lintegral_congr_ae hmul_r_sub).symm
          _ = ∫⁻ x in Set.Iio h, (r_sub x)⁻¹ ∂((G : Measure Fitness).withDensity r_sub) :=
              (setLIntegral_withDensity_mul hr_sub_meas hr_sub_meas.inv measurableSet_Iio).symm
          _ = ∫⁻ x in Set.Iio h, (r_sub x)⁻¹ ∂(((G : Measure Fitness).withDensity r_sub).restrict
                (Set.Iio h)) := by
              rw [Measure.restrict_restrict measurableSet_Iio, Set.inter_self]
          _ = ∫⁻ x in Set.Iio h, (r_sub x)⁻¹
                ∂((ENNReal.ofReal (b : ℝ) • (Q : Measure Fitness)).restrict (Set.Iio h)) := by
              rw [hwd_sub_restr]
          _ = ENNReal.ofReal (b : ℝ) * ∫⁻ x in Set.Iio h, (r_sub x)⁻¹ ∂(Q : Measure Fitness) := by
              rw [Measure.restrict_restrict measurableSet_Iio, Set.inter_self,
                setLIntegral_smul_measure, smul_eq_mul]
          _ = ENNReal.ofReal (b : ℝ) * ∫⁻ x : Fitness, (r_sub x)⁻¹ ∂(Q : Measure Fitness) := by
              congr 1
              have hcompl_null : (Q : Measure Fitness) (Set.Iio h)ᶜ = 0 := by
                have hcompl_eq : (Set.Iio h)ᶜ = {h} ∪ Set.Ioi h := by
                  ext (x : Fitness)
                  simp only [Set.mem_compl_iff, Set.mem_Iio, not_lt, Set.mem_union,
                    Set.mem_singleton_iff, Set.mem_Ioi]
                  exact le_iff_eq_or_lt.trans (or_congr_left eq_comm)
                rw [hcompl_eq, measure_union_null_iff]
                exact ⟨hQ_atom, supSupport_le_iff.mp hQh⟩
              have hrestr_Q : (Q : Measure Fitness).restrict (Set.Iio h) = (Q : Measure Fitness) :=
                Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hcompl_null)
              change ∫⁻ x : Fitness, (r_sub x)⁻¹ ∂((Q : Measure Fitness).restrict (Set.Iio h)) = _
              rw [hrestr_Q]
          _ = ENNReal.ofReal (b : ℝ) * kingmanCriticalIntegral Q h := rfl
      rw [hG_Iio_eq]
      calc (1 : ℝ≥0∞)
          = ENNReal.ofReal (b : ℝ) * (ENNReal.ofReal (b : ℝ))⁻¹ :=
            (ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hb_pos).ne' ENNReal.ofReal_ne_top).symm
        _ ≤ ENNReal.ofReal (b : ℝ) * kingmanCriticalIntegral Q h :=
            mul_le_mul_right hcrit_ge (ENNReal.ofReal (b : ℝ))
    have hG_univ_gt1 : 1 < (G : Measure Fitness) Set.univ := by
      have hsum := measure_add_measure_compl (s := Set.Iio h) measurableSet_Iio
        (μ := (G : Measure Fitness))
      have hcompl_pos : 0 < (G : Measure Fitness) (Set.Iio h)ᶜ :=
        lt_of_lt_of_le (pos_iff_ne_zero.mpr hG_atom_ne)
          (measure_mono fun x hx ↦
            Set.mem_compl (by rw [Set.mem_singleton_iff.mp hx]; exact lt_irrefl h))
      rw [← hsum]
      simpa only [add_zero] using
        ENNReal.add_lt_add_of_le_of_lt ENNReal.one_ne_top hG_Iio_ge1 hcompl_pos
    rw [measure_univ] at hG_univ_gt1
    exact lt_irrefl 1 hG_univ_gt1
  have hG_sing_zero : (G : Measure Fitness) {h} = 0 ∨ (1 - (b : ℝ)) * (h : ℝ) < θ_G := by
    rcases eq_or_lt_of_le (hθ_ge.trans hθ_G_ge) with h_eq | hgt
    · exact Or.inl (hG_sing_zero_of_eq h_eq.symm)
    · exact Or.inr hgt
  have hae_den_G : ∀ᵐ (x : Fitness) ∂(G : Measure Fitness),
      0 < θ_G - (1 - (b : ℝ)) * (x : ℝ) := by
    rcases hG_sing_zero with hG_atom0 | hgt
    · have hne_ae : ∀ᵐ (x : Fitness) ∂(G : Measure Fitness), x ≠ h := by
        rw [ae_iff]; simpa [Set.compl_ofPred] using hG_atom0
      filter_upwards [ae_le_supSupport G, hne_ae] with x hx hne
      have hxlt : (x : ℝ) < (h : ℝ) :=
        Subtype.coe_lt_coe.mpr (lt_of_le_of_ne (hx.trans hG_spec.1) hne)
      nlinarith [hθ_ge.trans hθ_G_ge]
    · filter_upwards [ae_le_supSupport G] with x hx
      have hxh : (x : ℝ) ≤ (h : ℝ) := Subtype.coe_le_coe.mpr (hx.trans hG_spec.1)
      nlinarith
  have hG_dens : ∀ A : Set Fitness, MeasurableSet A →
      (G : Measure Fitness) A =
        ∫⁻ x in A, ENNReal.ofReal ((b : ℝ) * θ_G / (θ_G - (1 - (b : ℝ)) * (x : ℝ)))
          ∂(Q : Measure Fitness) := by
    intro A hA
    have hG_A := congrArg (fun u : FitnessLaw ↦ (u : Measure Fitness) A) hG_fix
    rw [coe_kingmanStep, _root_.add_apply, _root_.smul_apply, _root_.smul_apply,
      smul_eq_mul, smul_eq_mul, coe_sizeBiased_apply (by change 0 < θ_G; exact hθ_G_pos) hA]
      at hG_A
    change ENNReal.ofReal (1 - (b : ℝ)) * ((ENNReal.ofReal θ_G)⁻¹ *
      ∫⁻ x in A, ENNReal.ofReal (x : ℝ) ∂(G : Measure Fitness)) +
      ENNReal.ofReal (b : ℝ) * (Q : Measure Fitness) A = (G : Measure Fitness) A at hG_A
    let r : Fitness → ℝ≥0∞ := fun x ↦
      ENNReal.ofReal (1 - (1 - (b : ℝ)) * (x : ℝ) / θ_G)
    have hr_meas : Measurable r := ENNReal.measurable_ofReal.comp
      (measurable_const.sub ((measurable_const.mul measurable_coe_fitness).div_const _))
    have hae_den_Q : ∀ᵐ (x : Fitness) ∂(Q : Measure Fitness),
        0 < θ_G - (1 - (b : ℝ)) * (x : ℝ) := by
      rcases hG_sing_zero with hG_atom0 | hgt
      · have hQ_atom0 : (Q : Measure Fitness) {h} = 0 := by
          have hsing := congrArg (fun u : FitnessLaw ↦ (u : Measure Fitness) {h}) hG_fix
          rw [coe_kingmanStep, _root_.add_apply, _root_.smul_apply, _root_.smul_apply,
            smul_eq_mul, smul_eq_mul, hG_atom0] at hsing
          have hQ_zero : ENNReal.ofReal (b : ℝ) * (Q : Measure Fitness) {h} = 0 :=
            (add_eq_zero.mp hsing).2
          rcases mul_eq_zero.mp hQ_zero with hb0' | hQ0'
          · exact absurd hb0' (ENNReal.ofReal_pos.mpr hb_pos).ne'
          · exact hQ0'
        have hne_ae : ∀ᵐ (x : Fitness) ∂(Q : Measure Fitness), x ≠ h := by
          rw [ae_iff]; simpa [Set.compl_ofPred] using hQ_atom0
        filter_upwards [ae_le_supSupport Q, hne_ae] with x hx hne
        have hxlt : (x : ℝ) < (h : ℝ) := Subtype.coe_lt_coe.mpr (lt_of_le_of_ne (hx.trans hQh) hne)
        nlinarith [hθ_ge.trans hθ_G_ge]
      · filter_upwards [ae_le_supSupport Q] with x hx
        have hxh : (x : ℝ) ≤ (h : ℝ) := Subtype.coe_le_coe.mpr (hx.trans hQh)
        nlinarith
    have hmul_r : ∀ᵐ (x : Fitness) ∂(G : Measure Fitness),
        r x * (r x)⁻¹ = 1 := by
      filter_upwards [hae_den_G] with x hd
      dsimp only [r]
      have hr_pos : 0 < 1 - (1 - (b : ℝ)) * (x : ℝ) / θ_G := by
        rw [sub_pos, div_lt_one hθ_G_pos]; linarith
      exact ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hr_pos).ne' ENNReal.ofReal_ne_top
    have hG_A_eq : (G : Measure Fitness) A = ∫⁻ x in A, r x * (r x)⁻¹ ∂(G : Measure Fitness) := by
      rw [← setLIntegral_one]
      exact (lintegral_congr_ae ((ae_restrict_iff' hA).mpr (hmul_r.mono fun _ hx _ ↦ hx))).symm
    have hwd_eq : (G : Measure Fitness).withDensity r =
        ENNReal.ofReal (b : ℝ) • (Q : Measure Fitness) := by
      ext B hB
      rw [withDensity_apply _ hB, smul_apply, smul_eq_mul]
      have hG_B := congrArg (fun u : FitnessLaw ↦ (u : Measure Fitness) B) hG_fix
      rw [coe_kingmanStep, _root_.add_apply, _root_.smul_apply, _root_.smul_apply,
        smul_eq_mul, smul_eq_mul, coe_sizeBiased_apply (by change 0 < θ_G; exact hθ_G_pos) hB]
        at hG_B
      change ENNReal.ofReal (1 - (b : ℝ)) * ((ENNReal.ofReal θ_G)⁻¹ *
        ∫⁻ x in B, ENNReal.ofReal (x : ℝ) ∂(G : Measure Fitness)) +
        ENNReal.ofReal (b : ℝ) * (Q : Measure Fitness) B = (G : Measure Fitness) B at hG_B
      have hsum_r : ∫⁻ x in B, (ENNReal.ofReal ((1 - (b : ℝ)) * (x : ℝ) / θ_G) + r x)
          ∂(G : Measure Fitness) = (G : Measure Fitness) B := by
        have hfn : (fun x : Fitness ↦ ENNReal.ofReal ((1 - (b : ℝ)) * (x : ℝ) / θ_G) + r x) =ᵐ[
            (G : Measure Fitness).restrict B] fun _ ↦ 1 := by
          filter_upwards [ae_restrict_of_ae hae_den_G] with x hd
          dsimp only [r]
          rw [← ENNReal.ofReal_add (div_nonneg (mul_nonneg h1b_pos.le x.2.1) hθ_G_pos.le)
            (sub_nonneg.mpr ((div_le_one hθ_G_pos).mpr (by linarith))),
            add_sub_cancel, ENNReal.ofReal_one]
        rw [lintegral_congr_ae hfn, setLIntegral_one]
      rw [lintegral_add_left
        (f := fun x : Fitness ↦ ENNReal.ofReal ((1 - (b : ℝ)) * (x : ℝ) / θ_G))
        (ENNReal.measurable_ofReal.comp
          ((measurable_const.mul measurable_coe_fitness).div_const _))] at hsum_r
      have hterm :
          ∫⁻ x in B, ENNReal.ofReal ((1 - (b : ℝ)) * (x : ℝ) / θ_G) ∂(G : Measure Fitness) =
          ENNReal.ofReal (1 - (b : ℝ)) * ((ENNReal.ofReal θ_G)⁻¹ *
            ∫⁻ x in B, ENNReal.ofReal (x : ℝ) ∂(G : Measure Fitness)) := by
        rw [← mul_assoc, ← lintegral_const_mul
          (f := fun x : Fitness ↦ ENNReal.ofReal (x : ℝ)) _
          (ENNReal.measurable_ofReal.comp measurable_coe_fitness)]
        refine lintegral_congr_ae (Eventually.of_forall fun x ↦ ?_)
        dsimp only
        rw [← ENNReal.ofReal_inv_of_pos hθ_G_pos, ← ENNReal.ofReal_mul h1b_pos.le,
          ← ENNReal.ofReal_mul' x.2.1]
        congr 1; ring
      rw [hterm] at hsum_r
      have hfin : ENNReal.ofReal (1 - (b : ℝ)) * ((ENNReal.ofReal θ_G)⁻¹ *
          ∫⁻ x in B, ENNReal.ofReal (x : ℝ) ∂(G : Measure Fitness)) ≠ ⊤ := by
        rw [← hterm]
        have hle_c : ∫⁻ x in B, ENNReal.ofReal ((1 - (b : ℝ)) * (x : ℝ) / θ_G)
            ∂(G : Measure Fitness) ≤
            ENNReal.ofReal ((1 - (b : ℝ)) / θ_G) * (G : Measure Fitness) B := by
          rw [← setLIntegral_const]
          refine setLIntegral_mono measurable_const fun x _ ↦ ?_
          exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right
            (mul_le_of_le_one_right h1b_pos.le x.2.2) hθ_G_pos.le)
        exact (hle_c.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
          (measure_lt_top _ _))).ne
      exact (ENNReal.add_right_inj hfin).mp (hsum_r.trans hG_B.symm)
    calc (G : Measure Fitness) A
        = ∫⁻ x in A, r x * (r x)⁻¹ ∂(G : Measure Fitness) := hG_A_eq
      _ = ∫⁻ x in A, (r x)⁻¹ ∂((G : Measure Fitness).withDensity r) :=
          (setLIntegral_withDensity_mul hr_meas hr_meas.inv hA).symm
      _ = ∫⁻ x in A, (r x)⁻¹ ∂(ENNReal.ofReal (b : ℝ) • (Q : Measure Fitness)) := by
          rw [hwd_eq]
      _ = ENNReal.ofReal (b : ℝ) * ∫⁻ x in A, (r x)⁻¹ ∂(Q : Measure Fitness) := by
          rw [setLIntegral_smul_measure, smul_eq_mul]
      _ = ∫⁻ x in A, ENNReal.ofReal (b : ℝ) * (r x)⁻¹ ∂(Q : Measure Fitness) :=
          (lintegral_const_mul _ hr_meas.inv).symm
      _ = ∫⁻ x in A, ENNReal.ofReal ((b : ℝ) * θ_G / (θ_G - (1 - (b : ℝ)) * (x : ℝ)))
            ∂(Q : Measure Fitness) := by
          refine lintegral_congr_ae ((ae_restrict_iff' hA).mpr (hae_den_Q.mono fun x hd _ ↦ ?_))
          dsimp only [r]
          have hr_pos : 0 < 1 - (1 - (b : ℝ)) * (x : ℝ) / θ_G := by
            rw [sub_pos, div_lt_one hθ_G_pos]; linarith
          rw [← ENNReal.ofReal_inv_of_pos hr_pos, ← ENNReal.ofReal_mul hb_pos.le]
          congr 1; field_simp [hθ_G_pos.ne', hd.ne']
  have hθ_G_sol : kingmanThetaIntegral b Q θ_G = 1 := by
    have huniv := hG_dens Set.univ MeasurableSet.univ
    rw [measure_univ, setLIntegral_univ] at huniv
    rw [kingmanThetaIntegral_def]
    refine (lintegral_congr_ae ?_).trans huniv.symm
    rcases hG_sing_zero with hG_atom0 | hgt
    · have hQ_atom0 : (Q : Measure Fitness) {h} = 0 := by
        have hsing := congrArg (fun u : FitnessLaw ↦ (u : Measure Fitness) {h}) hG_fix
        rw [coe_kingmanStep, _root_.add_apply, _root_.smul_apply, _root_.smul_apply,
          smul_eq_mul, smul_eq_mul, hG_atom0] at hsing
        have hQ_zero : ENNReal.ofReal (b : ℝ) * (Q : Measure Fitness) {h} = 0 :=
          (add_eq_zero.mp hsing).2
        rcases mul_eq_zero.mp hQ_zero with hb0' | hQ0'
        · exact absurd hb0' (ENNReal.ofReal_pos.mpr hb_pos).ne'
        · exact hQ0'
      have hne_ae : ∀ᵐ (x : Fitness) ∂(Q : Measure Fitness), x ≠ h := by
        rw [ae_iff]; simpa [Set.compl_ofPred] using hQ_atom0
      filter_upwards [ae_le_supSupport Q, hne_ae] with x hx hne
      have hxlt : (x : ℝ) < (h : ℝ) := Subtype.coe_lt_coe.mpr (lt_of_le_of_ne (hx.trans hQh) hne)
      have hd : 0 < θ_G - (1 - (b : ℝ)) * (x : ℝ) := by nlinarith [hθ_ge.trans hθ_G_ge]
      exact (ENNReal.ofReal_div_of_pos hd).symm
    · filter_upwards [ae_le_supSupport Q] with x hx
      have hxh : (x : ℝ) ≤ (h : ℝ) := Subtype.coe_le_coe.mpr (hx.trans hQh)
      have hd : 0 < θ_G - (1 - (b : ℝ)) * (x : ℝ) := by nlinarith
      exact (ENNReal.ofReal_div_of_pos hd).symm
  have huniq := existsUnique_kingmanTheta hb0 hb1 hQ0 hQh hcrit_ge
  have hθ_eq_G : θ_G = θ := huniq.unique ⟨hθ_ge.trans hθ_G_ge, hθ_G_sol⟩ ⟨hθ_ge, hθ_eq⟩
  apply ProbabilityMeasure.toMeasure_injective
  ext A hA
  rw [hG_dens A hA, hθ_eq_G, coe_kingmanSubcriticalLaw hb0 hb1 hQ0 hQh hθ_ge hθ_eq,
    withDensity_apply _ hA]

lemma quenchedLimit_const_eq_kingmanSupercriticalLaw {b : Fitness} {Q : FitnessLaw} {h : Fitness}
    (hb0 : 0 < b) (hb1 : b < 1) (hQ0 : Q ≠ diracLaw 0) (hQh : supSupport Q ≤ h)
    (hcrit : kingmanCriticalIntegral Q h < (ENNReal.ofReal (b : ℝ))⁻¹) :
    quenchedLimit (fun _ ↦ b) Q h 0 = kingmanSupercriticalLaw b Q h := by
  obtain ⟨hb_pos, h1b_pos, hh_pos⟩ := kingman_pos_consts hb0 hb1 hQ0 hQh
  have hcrit_fin : kingmanCriticalIntegral Q h < ⊤ := lt_of_lt_of_le hcrit le_top
  obtain ⟨hQ_atom, hae_lt⟩ := ae_lt_of_kingmanCriticalIntegral_lt_top hQ0 hQh hcrit_fin
  let G := quenchedLimit (fun _ ↦ b) Q h 0
  let K := kingmanSupercriticalLaw b Q h
  have hG_spec := quenchedLimit_spec (fun _ ↦ b) Q h hQ0 hQh (fun _ ↦ hb1) 0
  have hG_fix : kingmanStep b Q G = G := quenchedLimit_const_fixed hb1 hQ0 hQh
  have hK_fix : kingmanStep b Q K = K :=
    kingmanStep_kingmanSupercriticalLaw hb0 hb1 hQ0 hQh hcrit
  let w : Fitness → ℝ≥0∞ := fun x ↦ ENNReal.ofReal ((b : ℝ) / (1 - (x : ℝ) / (h : ℝ)))
  have hw_meas : Measurable w := ENNReal.measurable_ofReal.comp
    (measurable_const.div (measurable_const.sub (measurable_coe_fitness.div_const _)))
  have hw_univ : ((Q : Measure Fitness).withDensity w) Set.univ =
      ENNReal.ofReal (b : ℝ) * kingmanCriticalIntegral Q h := by
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
    rw [kingmanCriticalIntegral_def, ← lintegral_const_mul
      (f := fun x : Fitness ↦ (ENNReal.ofReal (1 - (x : ℝ) / (h : ℝ)))⁻¹)
      (ENNReal.ofReal (b : ℝ))
      (ENNReal.measurable_ofReal.comp
        (measurable_const.sub (measurable_coe_fitness.div_const (h : ℝ)))).inv]
    refine lintegral_congr_ae ?_
    filter_upwards [hae_lt] with x hxh
    have h1x_pos : 0 < 1 - (x : ℝ) / (h : ℝ) := by
      rw [sub_pos, div_lt_one hh_pos]; exact Subtype.coe_lt_coe.mpr hxh
    dsimp only [w]
    rw [← ENNReal.ofReal_inv_of_pos h1x_pos, ← ENNReal.ofReal_mul hb_pos.le, div_eq_mul_inv]
  have hw_lt1 : ((Q : Measure Fitness).withDensity w) Set.univ < 1 := by
    rw [hw_univ]
    calc ENNReal.ofReal (b : ℝ) * kingmanCriticalIntegral Q h
        < ENNReal.ofReal (b : ℝ) * (ENNReal.ofReal (b : ℝ))⁻¹ :=
          ENNReal.mul_lt_mul_right (ENNReal.ofReal_pos.mpr hb_pos).ne' ENNReal.ofReal_ne_top hcrit
      _ = 1 := ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hb_pos).ne' ENNReal.ofReal_ne_top
  have hcoe_sup : (K : Measure Fitness) =
      (Q : Measure Fitness).withDensity w +
        (1 - ((Q : Measure Fitness).withDensity w) Set.univ) • Measure.dirac h := by
    dsimp only [K]
    rw [kingmanSupercriticalLaw_def]
    exact congrArg ProbabilityMeasure.toMeasure (dite_eq_left_of_eq_true (eq_true hw_lt1.le))
  have hK_supp : supSupport K ≤ h := by
    rw [supSupport_le_iff, hcoe_sup, _root_.add_apply, _root_.smul_apply, smul_eq_mul,
      withDensity_apply _ measurableSet_Ioi,
      setLIntegral_measure_zero _ _ (supSupport_le_iff.mp hQh),
      Measure.dirac_apply' _ measurableSet_Ioi,
      Set.indicator_of_notMem (Set.notMem_Ioi.mpr le_rfl), mul_zero, add_zero]
  have hGK_comp : CompLtOrder h (G : Measure Fitness) (K : Measure Fitness) := by
    intro A hA hAIio
    refine le_of_tendsto_of_tendsto
      (quenchedLimit_tendsto_apply (fun _ ↦ b) Q h hQ0 hQh (fun _ ↦ hb1) 0 hA)
      tendsto_const_nhds ?_
    refine Eventually.of_forall fun n ↦ ?_
    change (backwardSeq (fun _ ↦ b) Q (diracLaw h) n 0 : Measure Fitness) A ≤
      (K : Measure Fitness) A
    rw [← forwardSeq_const_eq_backwardSeq]
    have hKn : forwardSeq (fun _ ↦ b) Q K n = K := by
      induction n with
      | zero => rfl
      | succ n ih => rw [forwardSeq_succ, ih, hK_fix]
    have hcomp_n := forwardSeq_const_compLtOrder hb1 hQ0 hQh hK_supp
      (compLtOrder_diracLaw_self h K) n A hA hAIio
    rwa [hKn] at hcomp_n
  let θ_G : ℝ := meanFitness G
  have hθ_G_ge : (1 - (b : ℝ)) * (h : ℝ) ≤ θ_G := by
    rw [← meanFitness_kingmanSupercriticalLaw hb0 hQ0 hQh hcrit]
    exact (hGK_comp.stochOrder hK_supp).meanFitness_le
  have hθ_G_eq : θ_G = (1 - (b : ℝ)) * (h : ℝ) := by
    refine le_antisymm ?_ hθ_G_ge
    by_contra hgt
    rw [not_le] at hgt
    have hθ_G_pos : 0 < θ_G := lt_trans (mul_pos h1b_pos hh_pos) hgt
    let r : Fitness → ℝ≥0∞ := fun x ↦
      ENNReal.ofReal (1 - (1 - (b : ℝ)) * (x : ℝ) / θ_G)
    have hr_meas : Measurable r := ENNReal.measurable_ofReal.comp
      (measurable_const.sub ((measurable_const.mul measurable_coe_fitness).div_const _))
    have hwd_eq : (G : Measure Fitness).withDensity r =
        ENNReal.ofReal (b : ℝ) • (Q : Measure Fitness) := by
      ext B hB
      rw [withDensity_apply _ hB, smul_apply, smul_eq_mul]
      have hG_B := congrArg (fun u : FitnessLaw ↦ (u : Measure Fitness) B) hG_fix
      rw [coe_kingmanStep, _root_.add_apply, _root_.smul_apply, _root_.smul_apply,
        smul_eq_mul, smul_eq_mul, coe_sizeBiased_apply (by change 0 < θ_G; exact hθ_G_pos) hB]
        at hG_B
      change ENNReal.ofReal (1 - (b : ℝ)) * ((ENNReal.ofReal θ_G)⁻¹ *
        ∫⁻ x in B, ENNReal.ofReal (x : ℝ) ∂(G : Measure Fitness)) +
        ENNReal.ofReal (b : ℝ) * (Q : Measure Fitness) B = (G : Measure Fitness) B at hG_B
      have hsum_r : ∫⁻ x in B, (ENNReal.ofReal ((1 - (b : ℝ)) * (x : ℝ) / θ_G) + r x)
          ∂(G : Measure Fitness) = (G : Measure Fitness) B := by
        have hfn : (fun x : Fitness ↦ ENNReal.ofReal ((1 - (b : ℝ)) * (x : ℝ) / θ_G) + r x) =ᵐ[
            (G : Measure Fitness).restrict B] fun _ ↦ 1 := by
          filter_upwards [ae_restrict_of_ae (ae_le_supSupport G)] with x hx
          have hxh : (x : ℝ) ≤ (h : ℝ) := Subtype.coe_le_coe.mpr (hx.trans hG_spec.1)
          dsimp only [r]
          rw [← ENNReal.ofReal_add (div_nonneg (mul_nonneg h1b_pos.le x.2.1) hθ_G_pos.le)
            (sub_nonneg.mpr ((div_le_one hθ_G_pos).mpr (by nlinarith))),
            add_sub_cancel, ENNReal.ofReal_one]
        rw [lintegral_congr_ae hfn, setLIntegral_one]
      rw [lintegral_add_left
        (f := fun x : Fitness ↦ ENNReal.ofReal ((1 - (b : ℝ)) * (x : ℝ) / θ_G))
        (ENNReal.measurable_ofReal.comp
          ((measurable_const.mul measurable_coe_fitness).div_const _))] at hsum_r
      have hterm :
          ∫⁻ x in B, ENNReal.ofReal ((1 - (b : ℝ)) * (x : ℝ) / θ_G) ∂(G : Measure Fitness) =
          ENNReal.ofReal (1 - (b : ℝ)) * ((ENNReal.ofReal θ_G)⁻¹ *
            ∫⁻ x in B, ENNReal.ofReal (x : ℝ) ∂(G : Measure Fitness)) := by
        rw [← mul_assoc, ← lintegral_const_mul
          (f := fun x : Fitness ↦ ENNReal.ofReal (x : ℝ)) _
          (ENNReal.measurable_ofReal.comp measurable_coe_fitness)]
        refine lintegral_congr_ae (Eventually.of_forall fun x ↦ ?_)
        dsimp only
        rw [← ENNReal.ofReal_inv_of_pos hθ_G_pos, ← ENNReal.ofReal_mul h1b_pos.le,
          ← ENNReal.ofReal_mul' x.2.1]
        congr 1; ring
      rw [hterm] at hsum_r
      have hfin : ENNReal.ofReal (1 - (b : ℝ)) * ((ENNReal.ofReal θ_G)⁻¹ *
          ∫⁻ x in B, ENNReal.ofReal (x : ℝ) ∂(G : Measure Fitness)) ≠ ⊤ := by
        rw [← hterm]
        have hle_c : ∫⁻ x in B, ENNReal.ofReal ((1 - (b : ℝ)) * (x : ℝ) / θ_G)
            ∂(G : Measure Fitness) ≤
            ENNReal.ofReal ((1 - (b : ℝ)) / θ_G) * (G : Measure Fitness) B := by
          rw [← setLIntegral_const]
          refine setLIntegral_mono measurable_const fun x _ ↦ ?_
          exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right
            (mul_le_of_le_one_right h1b_pos.le x.2.2) hθ_G_pos.le)
        exact (hle_c.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
          (measure_lt_top _ _))).ne
      exact (ENNReal.add_right_inj hfin).mp (hsum_r.trans hG_B.symm)
    have hmul_r : ∀ᵐ (x : Fitness) ∂(G : Measure Fitness), (r x)⁻¹ * r x = 1 := by
      filter_upwards [ae_le_supSupport G] with x hx
      have hxh : (x : ℝ) ≤ (h : ℝ) := Subtype.coe_le_coe.mpr (hx.trans hG_spec.1)
      have hr_pos : 0 < 1 - (1 - (b : ℝ)) * (x : ℝ) / θ_G := by
        rw [sub_pos, div_lt_one hθ_G_pos]; nlinarith
      dsimp only [r]
      exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hr_pos).ne' ENNReal.ofReal_ne_top
    have huniv1 : kingmanThetaIntegral b Q θ_G = 1 := by
      have hmul_pi : (fun x ↦ (r x)⁻¹ * r x) = r * r⁻¹ := by
        ext x; simp [Pi.mul_apply, mul_comm]
      have h1 : (1 : ℝ≥0∞) = ∫⁻ x, (r * r⁻¹) x ∂(G : Measure Fitness) := by
        rw [← hmul_pi, lintegral_congr_ae hmul_r, lintegral_one, measure_univ]
      rw [← lintegral_withDensity_eq_lintegral_mul _ hr_meas hr_meas.inv, hwd_eq,
        lintegral_smul_measure, smul_eq_mul, ← lintegral_const_mul _ hr_meas.inv] at h1
      rw [kingmanThetaIntegral_def, h1]
      refine lintegral_congr_ae ?_
      filter_upwards [ae_le_supSupport Q] with x hx
      have hxh : (x : ℝ) ≤ (h : ℝ) := Subtype.coe_le_coe.mpr (hx.trans hQh)
      have hr_pos : 0 < 1 - (1 - (b : ℝ)) * (x : ℝ) / θ_G := by
        rw [sub_pos, div_lt_one hθ_G_pos]; nlinarith
      have hd : 0 < θ_G - (1 - (b : ℝ)) * (x : ℝ) := by nlinarith
      dsimp only [r, Pi.inv_apply]
      rw [← ENNReal.ofReal_inv_of_pos hr_pos, ← ENNReal.ofReal_mul hb_pos.le,
        ← ENNReal.ofReal_div_of_pos hd]
      congr 1; field_simp [hθ_G_pos.ne', hd.ne']
    have hlt_bd := kingmanThetaIntegral_strictAnti hb0 hb1 hQ0 hQh le_rfl hgt
      (by rw [kingmanThetaIntegral_boundary hb0 hb1 hQ0 hQh]
          exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hcrit_fin)
    rw [huniv1, kingmanThetaIntegral_boundary hb0 hb1 hQ0 hQh] at hlt_bd
    exact not_lt_of_ge hw_lt1.le (hw_univ ▸ hlt_bd)
  have hm_pos : 0 < (1 - (b : ℝ)) * (h : ℝ) := mul_pos h1b_pos hh_pos
  have hmean_G_eq : meanFitness G = (1 - (b : ℝ)) * (h : ℝ) := hθ_G_eq
  have hG_Iio : ∀ A : Set Fitness, MeasurableSet A → A ⊆ Set.Iio h →
      (G : Measure Fitness) A = ((Q : Measure Fitness).withDensity w) A := by
    intro A hA hAIio
    have hG_A := congrArg (fun u : FitnessLaw ↦ (u : Measure Fitness) A) hG_fix
    rw [coe_kingmanStep, _root_.add_apply, _root_.smul_apply, _root_.smul_apply,
      smul_eq_mul, smul_eq_mul,
      coe_sizeBiased_apply (by change 0 < θ_G; exact hθ_G_eq ▸ hm_pos) hA] at hG_A
    change ENNReal.ofReal (1 - (b : ℝ)) * ((ENNReal.ofReal θ_G)⁻¹ *
      ∫⁻ x in A, ENNReal.ofReal (x : ℝ) ∂(G : Measure Fitness)) +
      ENNReal.ofReal (b : ℝ) * (Q : Measure Fitness) A = (G : Measure Fitness) A at hG_A
    rw [hθ_G_eq] at hG_A
    let r : Fitness → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (1 - (x : ℝ) / (h : ℝ))
    have hr_meas : Measurable r := ENNReal.measurable_ofReal.comp
      (measurable_const.sub (measurable_coe_fitness.div_const _))
    have hwd_Iio : ∀ B : Set Fitness, MeasurableSet B → B ⊆ Set.Iio h →
        ((G : Measure Fitness).withDensity r) B =
          ENNReal.ofReal (b : ℝ) * (Q : Measure Fitness) B := by
      intro B hB hBIio
      rw [withDensity_apply _ hB]
      have hG_B := congrArg (fun u : FitnessLaw ↦ (u : Measure Fitness) B) hG_fix
      rw [coe_kingmanStep, _root_.add_apply, _root_.smul_apply, _root_.smul_apply,
        smul_eq_mul, smul_eq_mul,
        coe_sizeBiased_apply (by change 0 < θ_G; exact hθ_G_eq ▸ hm_pos) hB, hmean_G_eq] at hG_B
      have hsum_B : ∫⁻ x in B, (ENNReal.ofReal ((x : ℝ) / (h : ℝ)) + r x) ∂(G : Measure Fitness) =
          (G : Measure Fitness) B := by
        have hfn : (fun x : Fitness ↦ ENNReal.ofReal ((x : ℝ) / (h : ℝ)) + r x) =ᵐ[
            (G : Measure Fitness).restrict B] fun _ ↦ 1 := by
          filter_upwards [ae_restrict_mem hB] with x hxB
          have hxlt : (x : ℝ) < (h : ℝ) := Subtype.coe_lt_coe.mpr (hBIio hxB)
          dsimp only [r]
          rw [← ENNReal.ofReal_add (div_nonneg x.2.1 hh_pos.le)
            (sub_nonneg.mpr ((div_le_one hh_pos).mpr hxlt.le)),
            add_sub_cancel, ENNReal.ofReal_one]
        rw [lintegral_congr_ae hfn, setLIntegral_one]
      rw [lintegral_add_left (f := fun x : Fitness ↦ ENNReal.ofReal ((x : ℝ) / (h : ℝ)))
        (ENNReal.measurable_ofReal.comp (measurable_coe_fitness.div_const _))] at hsum_B
      have htermB :
          ∫⁻ x in B, ENNReal.ofReal ((x : ℝ) / (h : ℝ)) ∂(G : Measure Fitness) =
          ENNReal.ofReal (1 - (b : ℝ)) * ((ENNReal.ofReal ((1 - (b : ℝ)) * (h : ℝ)))⁻¹ *
            ∫⁻ x in B, ENNReal.ofReal (x : ℝ) ∂(G : Measure Fitness)) := by
        have hc : ENNReal.ofReal (1 - (b : ℝ)) * (ENNReal.ofReal ((1 - (b : ℝ)) * (h : ℝ)))⁻¹ =
            (ENNReal.ofReal (h : ℝ))⁻¹ := by
          rw [ENNReal.ofReal_mul h1b_pos.le,
            ENNReal.mul_inv (Or.inl (ENNReal.ofReal_pos.mpr h1b_pos).ne')
              (Or.inl ENNReal.ofReal_ne_top),
            ← mul_assoc,
            ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr h1b_pos).ne' ENNReal.ofReal_ne_top,
            one_mul]
        rw [← mul_assoc, hc, ← lintegral_const_mul
          (f := fun x : Fitness ↦ ENNReal.ofReal (x : ℝ)) _
          (ENNReal.measurable_ofReal.comp measurable_coe_fitness)]
        refine lintegral_congr_ae (Eventually.of_forall fun x ↦ ?_)
        dsimp only
        rw [← ENNReal.ofReal_inv_of_pos hh_pos, ← ENNReal.ofReal_mul (inv_nonneg.mpr hh_pos.le),
          div_eq_inv_mul]
      rw [htermB] at hsum_B
      have hfinB : ENNReal.ofReal (1 - (b : ℝ)) * ((ENNReal.ofReal ((1 - (b : ℝ)) * (h : ℝ)))⁻¹ *
          ∫⁻ x in B, ENNReal.ofReal (x : ℝ) ∂(G : Measure Fitness)) ≠ ⊤ := by
        rw [← htermB]
        exact ((setLIntegral_mono measurable_const fun x hxB ↦
          ENNReal.ofReal_le_one.mpr ((div_le_one hh_pos).mpr
            (Subtype.coe_lt_coe.mpr (hBIio hxB)).le)).trans_eq
          (setLIntegral_one B)).trans_lt (measure_lt_top _ _) |>.ne
      exact (ENNReal.add_right_inj hfinB).mp (hsum_B.trans hG_B.symm)
    have hwd_restr : ((G : Measure Fitness).withDensity r).restrict (Set.Iio h) =
        (ENNReal.ofReal (b : ℝ) • (Q : Measure Fitness)).restrict (Set.Iio h) := by
      ext B hB
      rw [Measure.restrict_apply hB, Measure.restrict_apply hB, smul_apply, smul_eq_mul]
      exact hwd_Iio (B ∩ Set.Iio h) (hB.inter measurableSet_Iio) Set.inter_subset_right
    have hmul_r : ∀ᵐ (x : Fitness) ∂((G : Measure Fitness).restrict (Set.Iio h)),
        r x * (r x)⁻¹ = 1 := by
      filter_upwards [ae_restrict_mem measurableSet_Iio] with x hx
      have hxlt : (x : ℝ) < (h : ℝ) := Subtype.coe_lt_coe.mpr hx
      have hr_pos : 0 < 1 - (x : ℝ) / (h : ℝ) := by rw [sub_pos, div_lt_one hh_pos]; exact hxlt
      dsimp only [r]
      exact ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hr_pos).ne' ENNReal.ofReal_ne_top
    have hmul_A : (fun _ : Fitness ↦ (1 : ℝ≥0∞)) =ᵐ[(G : Measure Fitness).restrict A]
        fun x ↦ r x * (r x)⁻¹ := by
      rw [Filter.EventuallyEq, ae_restrict_iff' hA]
      filter_upwards [(ae_restrict_iff' measurableSet_Iio).mp hmul_r] with x hx hxA
      exact (hx (hAIio hxA)).symm
    calc (G : Measure Fitness) A
        = ∫⁻ x in A, r x * (r x)⁻¹ ∂(G : Measure Fitness) := by
            rw [← setLIntegral_one (s := A) (μ := (G : Measure Fitness))]
            exact lintegral_congr_ae hmul_A
      _ = ∫⁻ x in A, (r x)⁻¹ ∂((G : Measure Fitness).withDensity r) :=
          (setLIntegral_withDensity_mul hr_meas hr_meas.inv hA).symm
      _ = ∫⁻ x in A, (r x)⁻¹ ∂(((G : Measure Fitness).withDensity r).restrict (Set.Iio h)) := by
          rw [Measure.restrict_restrict hA, Set.inter_eq_left.mpr hAIio]
      _ = ∫⁻ x in A, (r x)⁻¹ ∂((ENNReal.ofReal (b : ℝ) • (Q : Measure Fitness)).restrict
            (Set.Iio h)) := by
          rw [hwd_restr]
      _ = ENNReal.ofReal (b : ℝ) * ∫⁻ x in A, (r x)⁻¹ ∂(Q : Measure Fitness) := by
          rw [Measure.restrict_restrict hA, Set.inter_eq_left.mpr hAIio, setLIntegral_smul_measure,
            smul_eq_mul]
      _ = ∫⁻ x in A, ENNReal.ofReal (b : ℝ) * (r x)⁻¹ ∂(Q : Measure Fitness) :=
          (lintegral_const_mul _ hr_meas.inv).symm
      _ = ((Q : Measure Fitness).withDensity w) A := by
          rw [withDensity_apply _ hA]
          refine lintegral_congr_ae ((ae_restrict_iff' hA).mpr (hae_lt.mono fun x hxh _ ↦ ?_))
          have h1x_pos : 0 < 1 - (x : ℝ) / (h : ℝ) := by
            rw [sub_pos, div_lt_one hh_pos]; exact Subtype.coe_lt_coe.mpr hxh
          dsimp only [r, w]
          rw [← ENNReal.ofReal_inv_of_pos h1x_pos, ← ENNReal.ofReal_mul hb_pos.le,
            div_eq_mul_inv, div_eq_mul_inv]
  apply ProbabilityMeasure.toMeasure_injective
  ext A hA
  have hsplit_G :=
    measure_inter_add_sdiff (μ := (G : Measure Fitness)) A (measurableSet_Iio (a := h))
  have hsplit_K :=
    measure_inter_add_sdiff (μ := (K : Measure Fitness)) A (measurableSet_Iio (a := h))
  have hcompl_null : ((Q : Measure Fitness).withDensity w) (Set.Iio h)ᶜ = 0 := by
    have hcompl_eq : (Set.Iio h)ᶜ = {h} ∪ Set.Ioi h := by
      ext (x : Fitness)
      simp only [Set.mem_compl_iff, Set.mem_Iio, not_lt, Set.mem_union,
        Set.mem_singleton_iff, Set.mem_Ioi]
      exact le_iff_eq_or_lt.trans (or_congr_left eq_comm)
    rw [hcompl_eq, measure_union_null_iff, withDensity_apply _ (measurableSet_singleton h),
      withDensity_apply _ measurableSet_Ioi]
    exact ⟨setLIntegral_measure_zero _ _ hQ_atom,
      setLIntegral_measure_zero _ _ (supSupport_le_iff.mp hQh)⟩
  have hwd_sdiff : ((Q : Measure Fitness).withDensity w) (A \ Set.Iio h) = 0 :=
    measure_mono_null (Set.sdiff_subset_compl A (Set.Iio h)) hcompl_null
  have hG_sdiff : (G : Measure Fitness) (A \ Set.Iio h) =
      @ite _ (h ∈ A) (Classical.propDecidable _)
        (1 - ((Q : Measure Fitness).withDensity w) Set.univ) 0 := by
    have hG_Iio_univ : (G : Measure Fitness) (Set.Iio h) =
        ((Q : Measure Fitness).withDensity w) Set.univ := by
      have hwd_Iio : ((Q : Measure Fitness).withDensity w) (Set.Iio h) =
          ((Q : Measure Fitness).withDensity w) Set.univ := by
        have hsum := measure_add_measure_compl (s := Set.Iio h) measurableSet_Iio
          (μ := (Q : Measure Fitness).withDensity w)
        rwa [hcompl_null, add_zero] at hsum
      rw [hG_Iio (Set.Iio h) measurableSet_Iio Subset.rfl, hwd_Iio]
    have hG_sing : (G : Measure Fitness) {h} =
        1 - ((Q : Measure Fitness).withDensity w) Set.univ := by
      have hsum := measure_add_measure_compl (s := Set.Iio h) measurableSet_Iio
        (μ := (G : Measure Fitness))
      have hcompl_eq : (G : Measure Fitness) (Set.Iio h)ᶜ = (G : Measure Fitness) {h} := by
        have hceq : (Set.Iio h)ᶜ = {h} ∪ Set.Ioi h := by
          ext (x : Fitness)
          simp only [Set.mem_compl_iff, Set.mem_Iio, not_lt, Set.mem_union,
            Set.mem_singleton_iff, Set.mem_Ioi]
          exact le_iff_eq_or_lt.trans (or_congr_left eq_comm)
        rw [hceq, measure_union (Set.disjoint_left.mpr fun _ h1 h2 ↦
          ne_of_lt h2 (Subtype.ext_iff.mp h1).symm) measurableSet_Ioi,
          supSupport_le_iff.mp hG_spec.1, add_zero]
      rw [hG_Iio_univ, hcompl_eq, measure_univ (μ := (G : Measure Fitness))] at hsum
      exact (ENNReal.sub_eq_of_eq_add_rev (lt_trans hw_lt1 ENNReal.one_lt_top).ne hsum.symm).symm
    split_ifs with hhA
    · rw [← hG_sing]
      refine le_antisymm ?_ (measure_mono fun x hx ↦
        ⟨(Set.mem_singleton_iff.mp hx).symm ▸ hhA,
         Set.notMem_Iio.mpr (le_of_eq (Set.mem_singleton_iff.mp hx).symm)⟩)
      have hsub : A \ Set.Iio h ⊆ {h} ∪ Set.Ioi h := fun x hx ↦
        (le_iff_eq_or_lt.mp (not_lt.mp hx.2)).imp (fun h1 ↦ Subtype.ext h1.symm) id
      calc (G : Measure Fitness) (A \ Set.Iio h)
          ≤ (G : Measure Fitness) ({h} ∪ Set.Ioi h) := measure_mono hsub
        _ ≤ (G : Measure Fitness) {h} + (G : Measure Fitness) (Set.Ioi h) := measure_union_le _ _
        _ = (G : Measure Fitness) {h} := by rw [supSupport_le_iff.mp hG_spec.1, add_zero]
    · refine measure_mono_null (fun x hx ↦ ?_) (supSupport_le_iff.mp hG_spec.1)
      rcases le_iff_eq_or_lt.mp (not_lt.mp hx.2) with heq | hgt
      · exact absurd (Subtype.ext heq.symm ▸ hx.1) hhA
      · exact hgt
  rw [← hsplit_G, ← hsplit_K,
    hG_Iio (A ∩ Set.Iio h) (hA.inter measurableSet_Iio) Set.inter_subset_right,
    hG_sdiff, hcoe_sup]
  simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ (hA.inter (measurableSet_Iio (a := h))),
    Measure.dirac_apply' _ (hA.diff (measurableSet_Iio (a := h)))]
  split_ifs with hhA <;> simp [hhA, hwd_sdiff]

end Papers.arxiv_2001_07033
