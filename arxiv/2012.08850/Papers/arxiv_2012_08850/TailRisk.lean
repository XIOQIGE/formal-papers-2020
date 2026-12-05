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
Wasserstein Ambiguity Sets", arXiv:2012.08850, https://arxiv.org/abs/2012.08850v1.
Original paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.Decision.RiskMeasure

/-!
# Right-Tail Value-at-Risk and Conditional Value-at-Risk

This module formalizes the right-tail Value-at-Risk (`Papers.arxiv_2012_08850.tailVaR`) and
Conditional Value-at-Risk (`tailCVaR`) definitions from Section II.A of Cherukuri and Hota,
*Consistency of Distributionally Robust Risk- and Chance-Constrained Optimization under Wasserstein
Ambiguity Sets* (`arXiv:2012.08850v1`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2012_08850.tailVaR`, `Papers.arxiv_2012_08850.tailVaR_def`,
  `Papers.arxiv_2012_08850.tailVaR_apply`, `Papers.arxiv_2012_08850.nonempty_tailVaR_set`,
  `Papers.arxiv_2012_08850.bddBelow_tailVaR_set`,
  `Papers.arxiv_2012_08850.tailVaR_eq_rvValueAtRisk`, `Papers.arxiv_2012_08850.tailVaR_le_iff`,
  `Papers.arxiv_2012_08850.measureReal_le_zero_ge_iff_tailVaR_le_zero`.
* `Papers.arxiv_2012_08850.tailCVaR`, `Papers.arxiv_2012_08850.tailCVaR_def`,
  `Papers.arxiv_2012_08850.tailCVaR_apply`,
  `Papers.arxiv_2012_08850.bddBelow_range_tailCVaR_obj`,
  `Papers.arxiv_2012_08850.tailCVaR_eq_rvExpectedShortfall`,
  `Papers.arxiv_2012_08850.exists_eq_tailCVaR`,
  `Papers.arxiv_2012_08850.tailVaR_le_tailCVaR`,
  `Papers.arxiv_2012_08850.tailCVaR_le_zero_iff_exists`,
  `Papers.arxiv_2012_08850.tailCVaR_lt_zero_iff_exists`,
  `Papers.arxiv_2012_08850.tailCVaR_lt_zero_of_forall_lt_zero`,
  `Papers.arxiv_2012_08850.tailCVaR_eq_inv_mul_setIntegral_of_noAtoms`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2012.08850v1`), Section II:

*  and :
  `tailVaR`, `tailVaR_def`, `tailVaR_apply`, `nonempty_tailVaR_set`, `bddBelow_tailVaR_set`,
  `tailVaR_eq_rvValueAtRisk`, `tailVaR_le_iff`, `measureReal_le_zero_ge_iff_tailVaR_le_zero`.
*  and :
  `tailCVaR`, `tailCVaR_def`, `tailCVaR_apply`, `bddBelow_range_tailCVaR_obj`,
  `tailCVaR_eq_rvExpectedShortfall`, `exists_eq_tailCVaR`, `tailVaR_le_tailCVaR`,
  `tailCVaR_le_zero_iff_exists`, `tailCVaR_lt_zero_iff_exists`,
  `tailCVaR_lt_zero_of_forall_lt_zero`, `tailCVaR_eq_inv_mul_setIntegral_of_noAtoms`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2012_08850

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

section TailVaR

variable {Ξ : Type*} [MeasurableSpace Ξ]

/-- Right-tail **Value-at-Risk** of a real-valued random variable `Y : Ξ → ℝ` under a probability
measure `P` at violation tolerance `α`, defined as the `(1 - α)`-quantile
`sInf {y : ℝ | 1 - α ≤ (P : Measure Ξ).real {ξ | Y ξ ≤ y}}`. -/
noncomputable def tailVaR (P : ProbabilityMeasure Ξ) (α : ℝ) (Y : Ξ → ℝ) : ℝ :=
  sInf {y : ℝ | 1 - α ≤ (P : Measure Ξ).real {ξ | Y ξ ≤ y}}

/-- Definitional unfolding of `tailVaR`. -/
theorem tailVaR_def (P : ProbabilityMeasure Ξ) (α : ℝ) :
    tailVaR P α = fun Y ↦ sInf {y : ℝ | 1 - α ≤ (P : Measure Ξ).real {ξ | Y ξ ≤ y}} := rfl

/-- Pointwise evaluation of `tailVaR`. -/
@[simp, grind =]
theorem tailVaR_apply (P : ProbabilityMeasure Ξ) (α : ℝ) (Y : Ξ → ℝ) :
    tailVaR P α Y = sInf {y : ℝ | 1 - α ≤ (P : Measure Ξ).real {ξ | Y ξ ≤ y}} := rfl

private lemma tailVaR_eq_rvValueAtRisk_of_aemeasurable (P : ProbabilityMeasure Ξ) (α : ℝ)
    {Y : Ξ → ℝ} (hY : AEMeasurable Y (P : Measure Ξ)) :
    tailVaR P α Y = rvValueAtRisk (P : Measure Ξ) (1 - α) Y := by
  rw [tailVaR_apply, rvValueAtRisk_apply, valueAtRisk_apply, Measure.quantile_def]
  congr 1; ext y
  simp only [Set.mem_ofPred_eq, Measure.cdf_map (P : Measure Ξ) Y hY y]; rfl

/-- For `α ∈ Set.Ioo 0 1`, the `(1 - α)`-quantile level set defining `tailVaR P α Y` is
nonempty. -/
theorem nonempty_tailVaR_set (P : ProbabilityMeasure Ξ) {α : ℝ} (hα : α ∈ Set.Ioo 0 1)
    (Y : Ξ → ℝ) :
    {y : ℝ | 1 - α ≤ (P : Measure Ξ).real {ξ | Y ξ ≤ y}}.Nonempty := by
  have hmono : Monotone fun n : ℕ ↦ {ξ : Ξ | Y ξ ≤ (n : ℝ)} :=
    fun _ _ hmn _ (hξ : Y _ ≤ _) ↦ hξ.trans (Nat.cast_le.mpr hmn)
  have hunion : (⋃ n : ℕ, {ξ : Ξ | Y ξ ≤ (n : ℝ)}) = Set.univ := by
    ext ξ
    simp only [mem_iUnion, mem_ofPred_eq, mem_univ, iff_true]
    obtain ⟨n, hn⟩ := exists_nat_ge (Y ξ)
    exact ⟨n, hn⟩
  have ht := tendsto_measure_iUnion_atTop (μ := (P : Measure Ξ)) hmono
  rw [hunion, measure_univ] at ht
  have ht_real : Tendsto (fun n : ℕ ↦ (P : Measure Ξ).real {ξ | Y ξ ≤ (n : ℝ)}) atTop (𝓝 1) := by
    simpa only [Function.comp_def, measureReal_def, ENNReal.toReal_one] using
      (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp ht
  obtain ⟨n, hn⟩ := (ht_real.eventually (eventually_gt_nhds (sub_lt_self 1 hα.1))).exists
  exact ⟨n, hn.le⟩

/-- For `α ∈ Set.Ioo 0 1` and measurable `Y`, the `(1 - α)`-quantile level set defining
`tailVaR P α Y` is bounded below. -/
theorem bddBelow_tailVaR_set (P : ProbabilityMeasure Ξ) {α : ℝ} (hα : α ∈ Set.Ioo 0 1)
    {Y : Ξ → ℝ} (hY : Measurable Y) :
    BddBelow {y : ℝ | 1 - α ≤ (P : Measure Ξ).real {ξ | Y ξ ≤ y}} := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα.2
  have _ : IsProbabilityMeasure ((P : Measure Ξ).map Y) :=
    (Measure.isProbabilityMeasure_map_iff hY.aemeasurable).mpr inferInstance
  have hset : {y : ℝ | 1 - α ≤ (P : Measure Ξ).real {ξ | Y ξ ≤ y}} =
      {y : ℝ | 1 - α ≤ cdf ((P : Measure Ξ).map Y) y} := by
    ext y
    simp only [Set.mem_ofPred_eq, Measure.cdf_map (P : Measure Ξ) Y hY.aemeasurable y]
    rfl
  rw [hset]
  exact Measure.bddBelow_setOf_le_cdf ((P : Measure Ξ).map Y) h1α

/-- Bridge identifying `tailVaR P α Y` with `rvValueAtRisk (P : Measure Ξ) (1 - α) Y` for any
measurable random variable `Y`. -/
theorem tailVaR_eq_rvValueAtRisk (P : ProbabilityMeasure Ξ) (α : ℝ) {Y : Ξ → ℝ}
    (hY : Measurable Y) :
    tailVaR P α Y = rvValueAtRisk (P : Measure Ξ) (1 - α) Y :=
  tailVaR_eq_rvValueAtRisk_of_aemeasurable P α hY.aemeasurable

/-- Galois quantile characterization of `tailVaR`: for `α ∈ Set.Ioo 0 1` and measurable `Y`,
`tailVaR P α Y ≤ y` holds if and only if `1 - α ≤ (P : Measure Ξ).real {ξ | Y ξ ≤ y}`. -/
theorem tailVaR_le_iff (P : ProbabilityMeasure Ξ) {α : ℝ} (hα : α ∈ Set.Ioo 0 1)
    {Y : Ξ → ℝ} (hY : Measurable Y) (y : ℝ) :
    tailVaR P α Y ≤ y ↔ 1 - α ≤ (P : Measure Ξ).real {ξ | Y ξ ≤ y} := by
  have _ : IsProbabilityMeasure ((P : Measure Ξ).map Y) :=
    (Measure.isProbabilityMeasure_map_iff hY.aemeasurable).mpr inferInstance
  rw [tailVaR_eq_rvValueAtRisk P α hY, rvValueAtRisk_apply, valueAtRisk_apply,
    Measure.quantile_le_iff ((P : Measure Ξ).map Y) (sub_pos.mpr hα.2) (sub_lt_self 1 hα.1),
    Measure.cdf_map (P : Measure Ξ) Y hY.aemeasurable y]
  rfl

/-- Chance-constraint quantile equivalence: for `α ∈ Set.Ioo 0 1` and measurable `Y`, the chance
constraint `1 - α ≤ (P : Measure Ξ).real {ξ | Y ξ ≤ 0}` is equivalent to `tailVaR P α Y ≤ 0`. -/
theorem measureReal_le_zero_ge_iff_tailVaR_le_zero (P : ProbabilityMeasure Ξ) {α : ℝ}
    (hα : α ∈ Set.Ioo 0 1) {Y : Ξ → ℝ} (hY : Measurable Y) :
    1 - α ≤ (P : Measure Ξ).real {ξ | Y ξ ≤ 0} ↔ tailVaR P α Y ≤ 0 :=
  (tailVaR_le_iff P hα hY 0).symm

end TailVaR

section TailCVaR

variable {Ξ : Type*} [MeasurableSpace Ξ]

/-- Right-tail **Conditional Value-at-Risk** of `Y : Ξ → ℝ` under `P` at violation tolerance `α`,
defined via the Rockafellar–Uryasev variational formula
`sInf (Set.range fun t : ℝ ↦ α⁻¹ * (∫ ξ, max (Y ξ + t) 0 ∂(P : Measure Ξ)) - t)`. -/
noncomputable def tailCVaR (P : ProbabilityMeasure Ξ) (α : ℝ) (Y : Ξ → ℝ) : ℝ :=
  sInf (Set.range fun t : ℝ ↦ α⁻¹ * (∫ ξ, max (Y ξ + t) 0 ∂(P : Measure Ξ)) - t)

/-- Definitional unfolding of `tailCVaR`. -/
theorem tailCVaR_def (P : ProbabilityMeasure Ξ) (α : ℝ) :
    tailCVaR P α = fun Y ↦
      sInf (Set.range fun t : ℝ ↦ α⁻¹ * (∫ ξ, max (Y ξ + t) 0 ∂(P : Measure Ξ)) - t) := rfl

/-- Pointwise evaluation of `tailCVaR`. -/
@[simp, grind =]
theorem tailCVaR_apply (P : ProbabilityMeasure Ξ) (α : ℝ) (Y : Ξ → ℝ) :
    tailCVaR P α Y =
      sInf (Set.range fun t : ℝ ↦ α⁻¹ * (∫ ξ, max (Y ξ + t) 0 ∂(P : Measure Ξ)) - t) := rfl

private lemma tailCVaR_obj_eq_rockafellarUryasevObj_neg (P : ProbabilityMeasure Ξ) (α : ℝ)
    {Y : Ξ → ℝ} (hY : Integrable Y (P : Measure Ξ)) (t : ℝ) :
    α⁻¹ * (∫ ξ, max (Y ξ + t) 0 ∂(P : Measure Ξ)) - t =
      rockafellarUryasevObj ((P : Measure Ξ).map Y) (1 - α) (-t) := by
  rw [rockafellarUryasevObj_apply, sub_sub_cancel,
    integral_map hY.aemeasurable (Continuous.aestronglyMeasurable (by fun_prop))]
  simp only [sub_neg_eq_add]; ring

private lemma range_tailCVaR_obj_eq (P : ProbabilityMeasure Ξ) (α : ℝ)
    {Y : Ξ → ℝ} (hY : Integrable Y (P : Measure Ξ)) :
    (Set.range fun t : ℝ ↦ α⁻¹ * (∫ ξ, max (Y ξ + t) 0 ∂(P : Measure Ξ)) - t) =
      Set.range (rockafellarUryasevObj ((P : Measure Ξ).map Y) (1 - α)) := by
  ext r
  simp only [Set.mem_range, tailCVaR_obj_eq_rockafellarUryasevObj_neg P α hY]
  exact ⟨fun ⟨t, ht⟩ ↦ ⟨-t, ht⟩, fun ⟨s, hs⟩ ↦ ⟨-s, by simpa only [neg_neg] using hs⟩⟩

private lemma isLeast_range_tailCVaR_obj (P : ProbabilityMeasure Ξ) {α : ℝ}
    (hα : α ∈ Set.Ioo 0 1) {Y : Ξ → ℝ} (hY : Integrable Y (P : Measure Ξ)) :
    IsLeast (Set.range fun t : ℝ ↦ α⁻¹ * (∫ ξ, max (Y ξ + t) 0 ∂(P : Measure Ξ)) - t)
      (rvExpectedShortfall (P : Measure Ξ) (1 - α) Y) := by
  have _ : IsProbabilityMeasure ((P : Measure Ξ).map Y) :=
    (Measure.isProbabilityMeasure_map_iff hY.aemeasurable).mpr inferInstance
  have hid : Integrable id ((P : Measure Ξ).map Y) :=
    (integrable_map_measure aestronglyMeasurable_id hY.aemeasurable).mpr hY
  have h1α : 1 - α ∈ Set.Ioo 0 1 := ⟨sub_pos.mpr hα.2, sub_lt_self 1 hα.1⟩
  rw [range_tailCVaR_obj_eq P α hY, rvExpectedShortfall_apply]
  exact isLeast_range_rockafellarUryasevObj hid h1α

/-- For `α ∈ Set.Ioo 0 1` and integrable `Y`, the Rockafellar–Uryasev objective values defining
`tailCVaR P α Y` are bounded below. -/
theorem bddBelow_range_tailCVaR_obj (P : ProbabilityMeasure Ξ) {α : ℝ}
    (hα : α ∈ Set.Ioo 0 1) {Y : Ξ → ℝ} (hY : Integrable Y (P : Measure Ξ)) :
    BddBelow (Set.range fun t : ℝ ↦ α⁻¹ * (∫ ξ, max (Y ξ + t) 0 ∂(P : Measure Ξ)) - t) :=
  (isLeast_range_tailCVaR_obj P hα hY).bddBelow

/-- Bridge identifying `tailCVaR P α Y` with `rvExpectedShortfall (P : Measure Ξ) (1 - α) Y`
when `α ∈ Set.Ioo 0 1` and `Y` is integrable under `P`. -/
theorem tailCVaR_eq_rvExpectedShortfall (P : ProbabilityMeasure Ξ) {α : ℝ}
    (hα : α ∈ Set.Ioo 0 1) {Y : Ξ → ℝ} (hY : Integrable Y (P : Measure Ξ)) :
    tailCVaR P α Y = rvExpectedShortfall (P : Measure Ξ) (1 - α) Y := by
  rw [tailCVaR_apply]
  exact (isLeast_range_tailCVaR_obj P hα hY).csInf_eq

/-- Attainment of the variational infimum defining `tailCVaR P α Y` for `α ∈ Set.Ioo 0 1` and
integrable `Y`. -/
theorem exists_eq_tailCVaR (P : ProbabilityMeasure Ξ) {α : ℝ} (hα : α ∈ Set.Ioo 0 1)
    {Y : Ξ → ℝ} (hY : Integrable Y (P : Measure Ξ)) :
    ∃ t : ℝ, α⁻¹ * (∫ ξ, max (Y ξ + t) 0 ∂(P : Measure Ξ)) - t = tailCVaR P α Y := by
  rw [tailCVaR_eq_rvExpectedShortfall P hα hY]
  exact (isLeast_range_tailCVaR_obj P hα hY).1

/-- Conditional Value-at-Risk dominates Value-at-Risk: `tailVaR P α Y ≤ tailCVaR P α Y` for
`α ∈ Set.Ioo 0 1` and integrable `Y`. -/
theorem tailVaR_le_tailCVaR (P : ProbabilityMeasure Ξ) {α : ℝ} (hα : α ∈ Set.Ioo 0 1)
    {Y : Ξ → ℝ} (hY : Integrable Y (P : Measure Ξ)) :
    tailVaR P α Y ≤ tailCVaR P α Y := by
  have _ : IsProbabilityMeasure ((P : Measure Ξ).map Y) :=
    (Measure.isProbabilityMeasure_map_iff hY.aemeasurable).mpr inferInstance
  have hid : Integrable id ((P : Measure Ξ).map Y) :=
    (integrable_map_measure aestronglyMeasurable_id hY.aemeasurable).mpr hY
  rw [tailVaR_eq_rvValueAtRisk_of_aemeasurable P α hY.aemeasurable,
    tailCVaR_eq_rvExpectedShortfall P hα hY, rvValueAtRisk_apply, rvExpectedShortfall_apply]
  exact valueAtRisk_le_expectedShortfall hid ⟨sub_pos.mpr hα.2, sub_lt_self 1 hα.1⟩

/-- Exact threshold reformulation of a nonpositive CVaR constraint: for `α ∈ Set.Ioo 0 1` and
integrable `Y`, `tailCVaR P α Y ≤ 0` holds if and only if there exists `t : ℝ` such that
`(∫ ξ, max (Y ξ + t) 0 ∂(P : Measure Ξ)) - t * α ≤ 0`. -/
theorem tailCVaR_le_zero_iff_exists (P : ProbabilityMeasure Ξ) {α : ℝ} (hα : α ∈ Set.Ioo 0 1)
    {Y : Ξ → ℝ} (hY : Integrable Y (P : Measure Ξ)) :
    tailCVaR P α Y ≤ 0 ↔ ∃ t : ℝ, (∫ ξ, max (Y ξ + t) 0 ∂(P : Measure Ξ)) - t * α ≤ 0 := by
  constructor
  · intro hle
    obtain ⟨t, ht⟩ := exists_eq_tailCVaR P hα hY
    refine ⟨t, ?_⟩
    have hmul : α * (α⁻¹ * (∫ ξ, max (Y ξ + t) 0 ∂(P : Measure Ξ)) - t) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hα.1.le (ht.trans_le hle)
    rw [mul_sub, mul_inv_cancel_left₀ hα.1.ne'] at hmul
    linarith
  · rintro ⟨t, ht⟩
    have hdiv : α⁻¹ * (∫ ξ, max (Y ξ + t) 0 ∂(P : Measure Ξ)) - t ≤ 0 := by
      have hmul : α⁻¹ * ((∫ ξ, max (Y ξ + t) 0 ∂(P : Measure Ξ)) - t * α) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hα.1.le) ht
      rw [mul_sub, mul_comm t α, inv_mul_cancel_left₀ hα.1.ne'] at hmul
      exact hmul
    rw [tailCVaR_apply]
    exact (csInf_le (bddBelow_range_tailCVaR_obj P hα hY) ⟨t, rfl⟩).trans hdiv

/-- Strict threshold reformulation of a negative CVaR constraint: for `α ∈ Set.Ioo 0 1` and
integrable `Y`, `tailCVaR P α Y < 0` holds if and only if there exists `t : ℝ` such that
`(∫ ξ, max (Y ξ + t) 0 ∂(P : Measure Ξ)) - t * α < 0`. -/
theorem tailCVaR_lt_zero_iff_exists (P : ProbabilityMeasure Ξ) {α : ℝ} (hα : α ∈ Set.Ioo 0 1)
    {Y : Ξ → ℝ} (hY : Integrable Y (P : Measure Ξ)) :
    tailCVaR P α Y < 0 ↔ ∃ t : ℝ, (∫ ξ, max (Y ξ + t) 0 ∂(P : Measure Ξ)) - t * α < 0 := by
  rw [tailCVaR_apply, csInf_lt_iff (bddBelow_range_tailCVaR_obj P hα hY) (Set.range_nonempty _)]
  constructor
  · rintro ⟨_, ⟨t, rfl⟩, ht⟩
    refine ⟨t, ?_⟩
    have hmul : α * (α⁻¹ * (∫ ξ, max (Y ξ + t) 0 ∂(P : Measure Ξ)) - t) < 0 :=
      mul_neg_of_pos_of_neg hα.1 ht
    rw [mul_sub, mul_inv_cancel_left₀ hα.1.ne'] at hmul
    linarith
  · rintro ⟨t, ht⟩
    refine ⟨_, ⟨t, rfl⟩, ?_⟩
    have hmul : α⁻¹ * ((∫ ξ, max (Y ξ + t) 0 ∂(P : Measure Ξ)) - t * α) < 0 :=
      mul_neg_of_pos_of_neg (inv_pos.mpr hα.1) ht
    rw [mul_sub, mul_comm t α, inv_mul_cancel_left₀ hα.1.ne'] at hmul
    exact hmul

/-- If `α ∈ Set.Ioo 0 1`, `Y` is integrable under `P`, and `Y ξ < 0` for every `ξ : Ξ`, then
`tailCVaR P α Y < 0`. -/
theorem tailCVaR_lt_zero_of_forall_lt_zero (P : ProbabilityMeasure Ξ) {α : ℝ}
    (hα : α ∈ Set.Ioo 0 1) {Y : Ξ → ℝ} (hY : Integrable Y (P : Measure Ξ))
    (hneg : ∀ ξ : Ξ, Y ξ < 0) :
    tailCVaR P α Y < 0 := by
  rw [tailCVaR_lt_zero_iff_exists P hα hY]
  let g : ℕ → Ξ → ℝ := fun k ξ ↦ max (1 + Y ξ * ((k : ℝ) + 1)) 0
  have hg_meas : ∀ k : ℕ, AEStronglyMeasurable (g k) (P : Measure Ξ) := fun k ↦
    ((hY.aestronglyMeasurable.mul_const ((k : ℝ) + 1)).const_add 1).sup aestronglyMeasurable_const
  have hg_bound : ∀ k : ℕ, ∀ᵐ ξ ∂(P : Measure Ξ), ‖g k ξ‖ ≤ 1 := fun k ↦
    ae_of_all _ fun ξ ↦ by
      have hk_pos : 0 < (k : ℝ) + 1 := by positivity
      have hle1 : 1 + Y ξ * ((k : ℝ) + 1) ≤ 1 := by
        linarith [mul_neg_of_neg_of_pos (hneg ξ) hk_pos]
      rw [Real.norm_of_nonneg (le_max_right _ _)]
      exact max_le hle1 zero_le_one
  have hg_lim : ∀ᵐ ξ ∂(P : Measure Ξ), Tendsto (fun k : ℕ ↦ g k ξ) atTop (𝓝 0) :=
    ae_of_all _ fun ξ ↦ by
      obtain ⟨K, hK⟩ := exists_nat_ge (-1 / Y ξ)
      refine tendsto_atTop_of_eventually_const (i₀ := K) fun k hk ↦ ?_
      have hk' : -1 / Y ξ ≤ (k : ℝ) + 1 := hK.trans (by exact_mod_cast Nat.le_succ_of_le hk)
      have hmul : Y ξ * ((k : ℝ) + 1) ≤ Y ξ * (-1 / Y ξ) :=
        mul_le_mul_of_nonpos_left hk' (hneg ξ).le
      rw [mul_div_cancel₀ _ (hneg ξ).ne] at hmul
      exact max_eq_right (by linarith)
  have hint_lim : Tendsto (fun k : ℕ ↦ ∫ ξ, g k ξ ∂(P : Measure Ξ)) atTop (𝓝 0) := by
    simpa only [integral_zero] using
      tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ)) hg_meas (integrable_const 1)
        hg_bound hg_lim
  obtain ⟨k, hk⟩ := (hint_lim.eventually (eventually_lt_nhds hα.1)).exists
  let t : ℝ := ((k : ℝ) + 1)⁻¹
  have ht_pos : 0 < t := inv_pos.mpr (by positivity)
  refine ⟨t, ?_⟩
  have hscale : (∫ ξ, max (Y ξ + t) 0 ∂(P : Measure Ξ)) = t * ∫ ξ, g k ξ ∂(P : Measure Ξ) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
    have hpt : t * g k ξ = max (Y ξ + t) 0 := by
      dsimp only [g]
      rw [mul_max_of_nonneg _ _ ht_pos.le, mul_zero]
      congr 1
      have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
      dsimp only [t]
      rw [mul_add, mul_one, mul_left_comm, inv_mul_cancel₀ hk1, mul_one, add_comm]
    exact hpt.symm
  rw [hscale]
  nlinarith [mul_lt_mul_of_pos_left hk ht_pos]

/-- Conditional expectation representation of `tailCVaR` for continuous (atomless) distributions:
when `α ∈ Set.Ioo 0 1`, `Y` is integrable under `P`, and `(P : Measure Ξ).map Y` is atomless
(`[NullSingletonClass ((P : Measure Ξ).map Y)]`),
`tailCVaR P α Y = α⁻¹ * ∫ ξ in {ξ | tailVaR P α Y ≤ Y ξ}, Y ξ ∂(P : Measure Ξ)`. -/
theorem tailCVaR_eq_inv_mul_setIntegral_of_noAtoms (P : ProbabilityMeasure Ξ) {α : ℝ}
    (hα : α ∈ Set.Ioo 0 1) {Y : Ξ → ℝ} (hY : Integrable Y (P : Measure Ξ))
    [NullSingletonClass ((P : Measure Ξ).map Y)] :
    tailCVaR P α Y = α⁻¹ * ∫ ξ in {ξ | tailVaR P α Y ≤ Y ξ}, Y ξ ∂(P : Measure Ξ) := by
  let μ : Measure ℝ := (P : Measure Ξ).map Y
  have _ : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff hY.aemeasurable).mpr inferInstance
  have hid : Integrable id μ :=
    (integrable_map_measure aestronglyMeasurable_id hY.aemeasurable).mpr hY
  have h1α : 1 - α ∈ Set.Ioo 0 1 := ⟨sub_pos.mpr hα.2, sub_lt_self 1 hα.1⟩
  let q : ℝ := tailVaR P α Y
  have hq_eq : q = valueAtRisk μ (1 - α) := by
    dsimp only [q, μ]
    rw [tailVaR_eq_rvValueAtRisk_of_aemeasurable P α hY.aemeasurable, rvValueAtRisk_apply]
  have hmax_eq : (fun x : ℝ ↦ max (x - q) 0) = (Set.Ici q).indicator (fun x ↦ x - q) := by
    ext x
    by_cases hqx : q ≤ x
    · rw [Set.indicator_of_mem hqx, max_eq_left (sub_nonneg.mpr hqx)]
    · rw [Set.indicator_of_notMem hqx, max_eq_right (sub_nonpos.mpr (le_of_not_ge hqx))]
  have hμ_Ici : μ.real (Set.Ici q) = α := by
    have hcdf_q : cdf μ q = 1 - α := by
      rw [hq_eq, valueAtRisk_apply]
      exact Measure.cdf_quantile_of_noAtoms μ h1α.1 h1α.2
    have hIio : μ.real (Set.Iio q) = 1 - α := by
      rw [measureReal_congr Iio_ae_eq_Iic, ← cdf_eq_real, hcdf_q]
    rw [← compl_Iio, measureReal_compl measurableSet_Iio, probReal_univ, hIio]
    ring
  have hint_sub : ∫ x, max (x - q) 0 ∂μ = (∫ x in Set.Ici q, x ∂μ) - q * α := by
    have hid_on : IntegrableOn (fun x : ℝ ↦ x) (Set.Ici q) μ := hid.integrableOn
    rw [hmax_eq, integral_indicator measurableSet_Ici,
      integral_sub hid_on (integrableOn_const (hs := measure_ne_top μ _)),
      setIntegral_const, smul_eq_mul, hμ_Ici, mul_comm α q]
  have hset_map : ∫ x in Set.Ici q, x ∂μ =
      ∫ ξ in {ξ | q ≤ Y ξ}, Y ξ ∂(P : Measure Ξ) :=
    setIntegral_map measurableSet_Ici
      (aestronglyMeasurable_id : AEStronglyMeasurable (fun x : ℝ ↦ x) μ) hY.aemeasurable
  rw [tailCVaR_eq_rvExpectedShortfall P hα hY, rvExpectedShortfall_apply]
  change expectedShortfall μ (1 - α) = α⁻¹ * ∫ ξ in {ξ | q ≤ Y ξ}, Y ξ ∂(P : Measure Ξ)
  rw [← rockafellarUryasevObj_valueAtRisk hid h1α, ← hq_eq, rockafellarUryasevObj_apply,
    sub_sub_cancel, hint_sub, hset_map, mul_sub, mul_comm q α, inv_mul_cancel_left₀ hα.1.ne']
  ring

end TailCVaR

end Papers.arxiv_2012_08850
