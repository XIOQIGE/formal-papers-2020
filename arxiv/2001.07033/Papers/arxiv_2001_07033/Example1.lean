module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Linglong Yuan, "Kingman's model with random mutation probabilities: convergence and
condensation I", arXiv:2001.07033 (2020-01-20), https://arxiv.org/abs/2001.07033. Original
paper copyright (c) 2020 Linglong Yuan, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2001_07033.CompoundInvariant

import TauCeti.MeasureTheory.Measure.Dirac
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Ext

/-!
# Two-Point Distributional Equation (`Example 1`, Section 3.3)

This module formalizes `Example 1` in Section 3.3 of Linglong Yuan, *Kingman's model with random
mutation probabilities: convergence and condensation I* (`arXiv:2001.07033`), where
`Q = \delta_c` (`0 < c < h < 1`) and `\nu = X \delta_c + (1 - X) \delta_h`:

- `twoPointLaw`, `twoPointLeftCoord`, `example1Step`: the two-point law
  `x \delta_c + (1 - x) \delta_h`, left-atom coordinate `u(\{c\})`, and scalar update map
  `\frac{c + (h\beta - c)(1 - x)}{c + (h - c)(1 - x)}`.
- `example1_twoPoint_invariantMeasure_iff`: invariance of `\nu` is equivalent to the scalar
  distributional equation `X \stackrel{d}{=} \frac{c + (h\beta - c)(1 - X)}{c + (h - c)(1 - X)}`.
- `example1_condensation_iff`: existence of a solution `X` with `0 \le X < 1` a.s. is equivalent
  to `\E[\ln(h(1 - \beta)/c)] > 0`.
- `example1_unique_law`: any two solutions with `X < 1` a.s. have the same distribution.

## Main declarations

- `Papers.arxiv_2001_07033.twoPointLaw`
- `Papers.arxiv_2001_07033.twoPointLeftCoord`
- `Papers.arxiv_2001_07033.example1Step`
- `Papers.arxiv_2001_07033.example1_twoPoint_invariantMeasure_iff`
- `Papers.arxiv_2001_07033.example1_condensation_iff`
- `Papers.arxiv_2001_07033.example1_unique_law`

## Source correspondence

- Section 3.3 (`Example 1`): `twoPointLaw`, `twoPointLeftCoord`, `example1Step`,
  `example1_twoPoint_invariantMeasure_iff`, `example1_condensation_iff`, `example1_unique_law`.

-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Topology unitInterval
open scoped ENNReal NNReal Topology BoundedContinuousFunction

namespace Papers.arxiv_2001_07033

/-! ### `Example 1`: Two-Point Fitness Support `{c, h}` (`Section 3.3`) -/

/-- Two-point fitness distribution `x \delta_c + (1 - x) \delta_h` on `[0, 1]`. -/
def twoPointLaw (c h x : Fitness) : FitnessLaw :=
  ProbabilityMeasure.convexComb
    (a := ENNReal.ofReal (x : ℝ)) (b := ENNReal.ofReal (1 - (x : ℝ)))
    (by
      rw [← ENNReal.ofReal_add (unitInterval.nonneg x) (unitInterval.one_sub_nonneg x),
        add_sub_cancel, ENNReal.ofReal_one])
    (diracLaw c) (diracLaw h)

@[simp, grind =]
lemma coe_twoPointLaw (c h x : Fitness) :
    (twoPointLaw c h x : Measure Fitness) =
      ENNReal.ofReal (x : ℝ) • Measure.dirac c +
        ENNReal.ofReal (1 - (x : ℝ)) • Measure.dirac h :=
  ProbabilityMeasure.toMeasure_convexComb _ _ _

lemma twoPointLaw_apply_left {c h : Fitness} (hc : c ≠ h) (x : Fitness) :
    (twoPointLaw c h x : Measure Fitness) {c} = ENNReal.ofReal (x : ℝ) := by
  simp [coe_twoPointLaw, hc.symm]

lemma twoPointLaw_apply_right {c h : Fitness} (hc : c ≠ h) (x : Fitness) :
    (twoPointLaw c h x : Measure Fitness) {h} = ENNReal.ofReal (1 - (x : ℝ)) := by
  simp [coe_twoPointLaw, hc]

lemma twoPointLaw_apply_compl (c h x : Fitness) :
    (twoPointLaw c h x : Measure Fitness) ({c, h}ᶜ) = 0 := by
  have hpair : MeasurableSet ({c, h} : Set Fitness) := (measurableSet_singleton h).insert c
  simp [coe_twoPointLaw, Measure.dirac_apply' _ hpair.compl]

private lemma measure_eq_of_twoPoint_support {c h : Fitness} (hc : c ≠ h)
    {μ₁ μ₂ : Measure Fitness}
    (h1 : μ₁ {c} = μ₂ {c}) (h2 : μ₁ {h} = μ₂ {h})
    (hc1 : μ₁ ({c, h}ᶜ) = 0) (hc2 : μ₂ ({c, h}ᶜ) = 0) :
    μ₁ = μ₂ := by
  ext s hs
  have hpair : MeasurableSet ({c, h} : Set Fitness) := (measurableSet_singleton h).insert c
  have hsplit : ∀ μ : Measure Fitness, μ s = μ (s ∩ {c}) + μ (s ∩ {h}) + μ (s \ {c, h}) :=
    fun μ ↦ by
    have hunion : s = (s ∩ {c}) ∪ (s ∩ {h}) ∪ (s \ {c, h}) := by
      ext y; simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_sdiff,
        Set.mem_insert_iff]; tauto
    have hd1 : Disjoint (s ∩ {c}) (s ∩ {h}) :=
      Set.disjoint_left.mpr fun _ hy1 hy2 ↦ hc (hy1.2.symm.trans hy2.2)
    have hd2 : Disjoint ((s ∩ {c}) ∪ (s ∩ {h})) (s \ {c, h}) :=
      Set.disjoint_left.mpr fun _ hy1 hy2 ↦ by
        rcases hy1 with hyc | hyh
        · exact hy2.2 (Or.inl hyc.2)
        · exact hy2.2 (Or.inr hyh.2)
    conv_lhs => rw [hunion]
    rw [measure_union hd2 (hs.diff hpair), measure_union hd1 (hs.inter (measurableSet_singleton h))]
  rw [hsplit μ₁, hsplit μ₂, measure_mono_null (Set.sdiff_subset_compl (s := s) (t := {c, h})) hc1,
    measure_mono_null (Set.sdiff_subset_compl (s := s) (t := {c, h})) hc2]
  congr 1; congr 1
  · by_cases hcs : c ∈ s
    · rw [Set.inter_eq_right.mpr (Set.singleton_subset_iff.mpr hcs), h1]
    · rw [Set.disjoint_iff_inter_eq_empty.mp (Set.disjoint_singleton_right.mpr hcs), measure_empty,
        measure_empty]
  · by_cases hhs : h ∈ s
    · rw [Set.inter_eq_right.mpr (Set.singleton_subset_iff.mpr hhs), h2]
    · rw [Set.disjoint_iff_inter_eq_empty.mp (Set.disjoint_singleton_right.mpr hhs), measure_empty,
        measure_empty]

/-- Left-atom coordinate `u(\{c\}) \in [0, 1]` extracting `x` from `x\delta_c + (1 - x)\delta_h`. -/
def twoPointLeftCoord (c : Fitness) (u : FitnessLaw) : Fitness :=
  ⟨(u : Measure Fitness).real {c}, measureReal_nonneg, measureReal_le_one⟩

lemma measurable_twoPointLeftCoord (c : Fitness) : Measurable (twoPointLeftCoord c) := by
  refine Measurable.subtype_mk ?_
  exact (ProbabilityMeasure.measurable_iff_forall_measurableSet_apply.mp measurable_id
    {c} (measurableSet_singleton c)).ennreal_toReal

lemma twoPointLeftCoord_twoPointLaw {c h : Fitness} (hc : c ≠ h) (x : Fitness) :
    twoPointLeftCoord c (twoPointLaw c h x) = x := by
  apply Subtype.ext
  dsimp only [twoPointLeftCoord]
  rw [Measure.real, twoPointLaw_apply_left hc, ENNReal.toReal_ofReal (unitInterval.nonneg x)]

lemma measurable_twoPointLaw (c h : Fitness) : Measurable (twoPointLaw c h) := by
  rw [ProbabilityMeasure.measurable_iff_forall_measurableSet_apply]
  intro s hs
  have heq :
      (fun x : Fitness ↦ (twoPointLaw c h x : Measure Fitness) s) =
        fun x : Fitness ↦
          ENNReal.ofReal (x : ℝ) * Measure.dirac c s +
            ENNReal.ofReal (1 - (x : ℝ)) * Measure.dirac h s := by
    ext x
    rw [coe_twoPointLaw, _root_.add_apply, _root_.smul_apply, _root_.smul_apply,
      smul_eq_mul, smul_eq_mul]
  rw [heq]
  exact ((ENNReal.measurable_ofReal.comp measurable_coe_fitness).mul measurable_const).add
    ((ENNReal.measurable_ofReal.comp (measurable_const.sub measurable_coe_fitness)).mul
      measurable_const)

lemma eq_twoPointLaw_of_compl_eq_zero {c h : Fitness} (hc : c ≠ h) {u : FitnessLaw}
    (hu : (u : Measure Fitness) ({c, h}ᶜ) = 0) :
    u = twoPointLaw c h (twoPointLeftCoord c u) := by
  apply ProbabilityMeasure.toMeasure_injective
  refine measure_eq_of_twoPoint_support hc ?_ ?_ hu (twoPointLaw_apply_compl c h _)
  · rw [twoPointLaw_apply_left hc]
    dsimp only [twoPointLeftCoord]
    rw [Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  · rw [twoPointLaw_apply_right hc]
    dsimp only [twoPointLeftCoord]
    have hpair_meas : MeasurableSet ({c, h} : Set Fitness) :=
      (measurableSet_singleton h).insert c
    have hsum := measure_add_measure_compl hpair_meas (μ := (u : Measure Fitness))
    rw [hu, add_zero, measure_univ] at hsum
    have hdisj : Disjoint ({c} : Set Fitness) {h} :=
      Set.disjoint_singleton.mpr hc
    have hunion : ({c, h} : Set Fitness) = {c} ∪ {h} := by
      ext y; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_union]
    rw [hunion, measure_union hdisj (measurableSet_singleton h)] at hsum
    have hreal := congrArg ENNReal.toReal hsum
    rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), ENNReal.toReal_one] at hreal
    have hhr : (u : Measure Fitness).real {h} = 1 - (u : Measure Fitness).real {c} := by
      rw [Measure.real, Measure.real]; linarith
    rw [← hhr, Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)]

lemma meanFitness_twoPointLaw (c h x : Fitness) :
    meanFitness (twoPointLaw c h x) = (c : ℝ) + ((h : ℝ) - (c : ℝ)) * (1 - (x : ℝ)) := by
  have hint_dirac : ∀ z : Fitness,
      Integrable (fun y : Fitness ↦ (y : ℝ)) (Measure.dirac z) := fun z ↦
    continuous_coe_fitness.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  change ∫ y : Fitness, (y : ℝ) ∂(twoPointLaw c h x : Measure Fitness) = _
  rw [coe_twoPointLaw,
    integral_add_measure
      ((hint_dirac c).smul_measure ENNReal.ofReal_ne_top)
      ((hint_dirac h).smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure,
    ENNReal.toReal_ofReal (unitInterval.nonneg x),
    ENNReal.toReal_ofReal (unitInterval.one_sub_nonneg x),
    smul_eq_mul, smul_eq_mul, integral_dirac, integral_dirac]
  ring

lemma supSupport_twoPointLaw_of_lt {c h x : Fitness} (hch : c < h) (hx1 : x < 1) :
    supSupport (twoPointLaw c h x) = h := by
  apply le_antisymm
  · rw [supSupport_le_iff]
    refine measure_mono_null (fun y hy ↦ ?_) (twoPointLaw_apply_compl c h x)
    rw [Set.mem_Ioi] at hy
    rw [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨(hch.trans hy).ne', hy.ne'⟩
  · refine le_csSup (OrderTop.bddAbove _) ?_
    change 0 < (twoPointLaw c h x : Measure Fitness) (Set.Ici h)
    have hsub : ({h} : Set Fitness) ⊆ Set.Ici h := Set.singleton_subset_iff.mpr le_rfl
    refine lt_of_lt_of_le ?_ (measure_mono hsub)
    rw [twoPointLaw_apply_right hch.ne, ENNReal.ofReal_pos, sub_pos]
    exact Subtype.coe_lt_coe.mpr hx1

/-- Scalar update map `\frac{c + (h\beta - c)(1 - x)}{c + (h - c)(1 - x)}` in `Example 1`. -/
def example1Step (c h b x : Fitness) : Fitness :=
  ⟨max 0 (min 1 (((c : ℝ) + ((h : ℝ) * (b : ℝ) - (c : ℝ)) * (1 - (x : ℝ))) /
    ((c : ℝ) + ((h : ℝ) - (c : ℝ)) * (1 - (x : ℝ))))),
    le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

lemma example1Step_coe_of_lt {c h : Fitness} (hc0 : 0 < c) (hch : c < h) (b x : Fitness) :
    (example1Step c h b x : ℝ) =
      ((c : ℝ) + ((h : ℝ) * (b : ℝ) - (c : ℝ)) * (1 - (x : ℝ))) /
        ((c : ℝ) + ((h : ℝ) - (c : ℝ)) * (1 - (x : ℝ))) := by
  dsimp only [example1Step]
  have hc_pos : 0 < (c : ℝ) := unitInterval.coe_pos.mpr hc0
  have hh_pos : 0 < (h : ℝ) := lt_trans hc_pos (Subtype.coe_lt_coe.mpr hch)
  have hhc_pos : 0 < (h : ℝ) - (c : ℝ) := sub_pos.mpr (Subtype.coe_lt_coe.mpr hch)
  have hx_nn : 0 ≤ (x : ℝ) := unitInterval.nonneg x
  have hb_nn : 0 ≤ (b : ℝ) := unitInterval.nonneg b
  have h1b_nn : 0 ≤ 1 - (b : ℝ) := unitInterval.one_sub_nonneg b
  have h1x_nn : 0 ≤ 1 - (x : ℝ) := unitInterval.one_sub_nonneg x
  have hden_pos : 0 < (c : ℝ) + ((h : ℝ) - (c : ℝ)) * (1 - (x : ℝ)) := by positivity
  have hnum_nn : 0 ≤ (c : ℝ) + ((h : ℝ) * (b : ℝ) - (c : ℝ)) * (1 - (x : ℝ)) := by
    have hrew : (c : ℝ) + ((h : ℝ) * (b : ℝ) - (c : ℝ)) * (1 - (x : ℝ)) =
        (c : ℝ) * (x : ℝ) + (h : ℝ) * (b : ℝ) * (1 - (x : ℝ)) := by ring
    rw [hrew]; positivity
  have hnum_le : (c : ℝ) + ((h : ℝ) * (b : ℝ) - (c : ℝ)) * (1 - (x : ℝ)) ≤
      (c : ℝ) + ((h : ℝ) - (c : ℝ)) * (1 - (x : ℝ)) := by
    have hdiff : ((c : ℝ) + ((h : ℝ) - (c : ℝ)) * (1 - (x : ℝ))) -
        ((c : ℝ) + ((h : ℝ) * (b : ℝ) - (c : ℝ)) * (1 - (x : ℝ))) =
        (h : ℝ) * (1 - (b : ℝ)) * (1 - (x : ℝ)) := by ring
    have hnn : 0 ≤ (h : ℝ) * (1 - (b : ℝ)) * (1 - (x : ℝ)) := by positivity
    linarith
  rw [min_eq_right ((div_le_one hden_pos).mpr hnum_le),
    max_eq_right (div_nonneg hnum_nn hden_pos.le)]

lemma kingmanStep_twoPointLaw {c h : Fitness} (hc0 : 0 < c) (hch : c < h) (b x : Fitness) :
    kingmanStep b (diracLaw c) (twoPointLaw c h x) =
      twoPointLaw c h (example1Step c h b x) := by
  apply ProbabilityMeasure.toMeasure_injective
  have hc_pos : 0 < (c : ℝ) := unitInterval.coe_pos.mpr hc0
  have hh_pos : 0 < (h : ℝ) := lt_trans hc_pos (Subtype.coe_lt_coe.mpr hch)
  have hhc_pos : 0 < (h : ℝ) - (c : ℝ) := sub_pos.mpr (Subtype.coe_lt_coe.mpr hch)
  have hx_nn : 0 ≤ (x : ℝ) := unitInterval.nonneg x
  have h1x_nn : 0 ≤ 1 - (x : ℝ) := unitInterval.one_sub_nonneg x
  set D : ℝ := (c : ℝ) + ((h : ℝ) - (c : ℝ)) * (1 - (x : ℝ))
  have hD_pos : 0 < D := by dsimp only [D]; positivity
  have hm_eq : meanFitness (twoPointLaw c h x) = D := meanFitness_twoPointLaw c h x
  have hm_pos : 0 < meanFitness (twoPointLaw c h x) := hm_eq ▸ hD_pos
  have hsb_c : (sizeBiased (twoPointLaw c h x) : Measure Fitness) {c} =
      ENNReal.ofReal ((c : ℝ) * (x : ℝ) / D) := by
    rw [coe_sizeBiased_apply hm_pos (measurableSet_singleton c),
      lintegral_singleton, twoPointLaw_apply_left hch.ne, hm_eq,
      ← ENNReal.ofReal_inv_of_pos hD_pos, ← ENNReal.ofReal_mul hc_pos.le,
      ← ENNReal.ofReal_mul (inv_nonneg.mpr hD_pos.le)]
    congr 1; ring
  have hsb_h : (sizeBiased (twoPointLaw c h x) : Measure Fitness) {h} =
      ENNReal.ofReal ((h : ℝ) * (1 - (x : ℝ)) / D) := by
    rw [coe_sizeBiased_apply hm_pos (measurableSet_singleton h),
      lintegral_singleton, twoPointLaw_apply_right hch.ne, hm_eq,
      ← ENNReal.ofReal_inv_of_pos hD_pos, ← ENNReal.ofReal_mul hh_pos.le,
      ← ENNReal.ofReal_mul (inv_nonneg.mpr hD_pos.le)]
    congr 1; ring
  have hsb_compl : (sizeBiased (twoPointLaw c h x) : Measure Fitness) ({c, h}ᶜ) = 0 := by
    have hpair_meas : MeasurableSet ({c, h} : Set Fitness) :=
      (measurableSet_singleton h).insert c
    rw [coe_sizeBiased_apply hm_pos hpair_meas.compl,
      setLIntegral_measure_zero _ _ (twoPointLaw_apply_compl c h x), mul_zero]
  refine measure_eq_of_twoPoint_support hch.ne ?_ ?_ ?_ (twoPointLaw_apply_compl c h _)
  · rw [coe_kingmanStep, _root_.add_apply, _root_.smul_apply, _root_.smul_apply,
      smul_eq_mul, smul_eq_mul, hsb_c, coe_diracLaw,
      Measure.dirac_apply' _ (measurableSet_singleton c),
      Set.indicator_of_mem (Set.mem_singleton c), Pi.one_apply, mul_one,
      twoPointLaw_apply_left hch.ne, example1Step_coe_of_lt hc0 hch,
      ← ENNReal.ofReal_mul (unitInterval.one_sub_nonneg b),
      ← ENNReal.ofReal_add (mul_nonneg (unitInterval.one_sub_nonneg b)
        (div_nonneg (mul_nonneg hc_pos.le hx_nn) hD_pos.le))
        (unitInterval.nonneg b)]
    congr 1
    dsimp only [D]
    field_simp [hD_pos.ne']
    ring
  · rw [coe_kingmanStep, _root_.add_apply, _root_.smul_apply, _root_.smul_apply,
      smul_eq_mul, smul_eq_mul, hsb_h, coe_diracLaw,
      Measure.dirac_apply' _ (measurableSet_singleton h),
      Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hch.ne), mul_zero, add_zero,
      twoPointLaw_apply_right hch.ne, example1Step_coe_of_lt hc0 hch,
      ← ENNReal.ofReal_mul (unitInterval.one_sub_nonneg b)]
    congr 1
    dsimp only [D]
    field_simp [hD_pos.ne']
    ring
  · have hpair_meas : MeasurableSet ({c, h} : Set Fitness) :=
      (measurableSet_singleton h).insert c
    rw [coe_kingmanStep, _root_.add_apply, _root_.smul_apply, _root_.smul_apply,
      smul_eq_mul, smul_eq_mul, hsb_compl, mul_zero, zero_add, coe_diracLaw,
      Measure.dirac_apply' _ hpair_meas.compl,
      Set.indicator_of_notMem (Set.notMem_compl_iff.mpr (by simp)), mul_zero]

/-- `Example 1` (distributional equation equivalence, `Section 3.3`): for `Q = \delta_c` with
`0 < c < h < 1`, a two-point random measure `\nu = X \delta_c + (1 - X) \delta_h` is an invariant
measure for `(\mathcal{L}, \delta_c)` if and only if `X` satisfies the scalar distributional
equation `X \stackrel{d}{=} \frac{c + (h\beta - c)(1 - X)}{c + (h - c)(1 - X)}` with `\beta`
independent of `X`. -/
theorem example1_twoPoint_invariantMeasure_iff.{u_1, u} {Ω : Type u_1} [MeasurableSpace Ω]
    {μ : Measure Ω} {ℒ : FitnessLaw}
    {c h : Fitness} (hc0 : 0 < c) (hch : c < h) {X : Ω → Fitness} (hX_meas : Measurable X) :
    IsInvariantMeasure.{u_1, u} μ ℒ (diracLaw c) (fun ω ↦ twoPointLaw c h (X ω)) ↔
      ∃ (Ω' : Type u) (_ : MeasurableSpace Ω') (μ' : Measure Ω') (_ : IsProbabilityMeasure μ')
        (β' X' : Ω' → Fitness),
        Measurable β' ∧ Measurable X' ∧
        μ'.map β' = (ℒ : Measure Fitness) ∧
        μ'.map X' = μ.map X ∧
        IndepFun β' X' μ' ∧
        IdentDistrib X' (fun ω' ↦ example1Step c h (β' ω') (X' ω')) μ' μ' := by
  have hmapX : Measure.map (fun ω ↦ twoPointLaw c h (X ω)) μ =
      Measure.map (twoPointLaw c h) (Measure.map X μ) :=
    (Measure.map_map (measurable_twoPointLaw c h) hX_meas).symm
  constructor
  · rintro ⟨_, Ω', mΩ', μ', hμ'_prob, β', ν', hβ'_meas, hν'_meas,
      hβ'_law, hν'_law, hindep, hid⟩
    let X' : Ω' → Fitness := fun ω' ↦ twoPointLeftCoord c (ν' ω')
    have hX'_meas : Measurable X' := (measurable_twoPointLeftCoord c).comp hν'_meas
    have hX'_law : μ'.map X' = μ.map X := by
      have h1 : X' = twoPointLeftCoord c ∘ ν' := rfl
      have h2 : X = (twoPointLeftCoord c ∘ twoPointLaw c h) ∘ X := by
        funext ω; exact (twoPointLeftCoord_twoPointLaw hch.ne (X ω)).symm
      rw [h1, ← Measure.map_map (measurable_twoPointLeftCoord c) hν'_meas, hν'_law, hmapX,
        Measure.map_map (measurable_twoPointLeftCoord c) (measurable_twoPointLaw c h),
        Measure.map_map ((measurable_twoPointLeftCoord c).comp (measurable_twoPointLaw c h))
          hX_meas, ← h2]
    have hν'_ae_twoPoint : ν' =ᵐ[μ'] fun ω' ↦ twoPointLaw c h (X' ω') := by
      have hpair_meas : MeasurableSet ({c, h} : Set Fitness) :=
        (measurableSet_singleton h).insert c
      let B : Set FitnessLaw := {u : FitnessLaw | (u : Measure Fitness) ({c, h}ᶜ) = 0}ᶜ
      have hB_meas : MeasurableSet B :=
        (measurableSet_eq_fun
          (ProbabilityMeasure.measurable_iff_forall_measurableSet_apply.mp measurable_id
            ({c, h}ᶜ) hpair_meas.compl)
          measurable_const).compl
      have hsupp : μ'.map ν' B = 0 := by
        rw [hν'_law, hmapX, Measure.map_apply (measurable_twoPointLaw c h) hB_meas,
          Measure.map_apply hX_meas ((measurable_twoPointLaw c h) hB_meas)]
        have hempty : (X ⁻¹' (twoPointLaw c h ⁻¹' B)) = ∅ := by
          ext ω
          simp only [Set.mem_preimage, B, Set.mem_compl_iff, Set.mem_ofPred_eq,
            twoPointLaw_apply_compl, not_true_eq_false, Set.mem_empty_iff_false]
        rw [hempty, measure_empty]
      rw [Measure.map_apply hν'_meas hB_meas] at hsupp
      have hae0 : ∀ᵐ ω' ∂μ', (ν' ω' : Measure Fitness) ({c, h}ᶜ) = 0 := by
        rw [ae_iff]; exact hsupp
      filter_upwards [hae0] with ω' hω'
      exact eq_twoPointLaw_of_compl_eq_zero hch.ne hω'
    refine ⟨Ω', mΩ', μ', hμ'_prob, β', X', hβ'_meas, hX'_meas, hβ'_law, hX'_law,
      hindep.comp measurable_id (measurable_twoPointLeftCoord c), ?_⟩
    have hid_step :
        IdentDistrib (fun ω' ↦ kingmanStep (β' ω') (diracLaw c) (ν' ω'))
          (fun ω' ↦ twoPointLaw c h (example1Step c h (β' ω') (X' ω'))) μ' μ' := by
      refine IdentDistrib.of_ae_eq
        (measurable_kingmanStep.comp
          (hβ'_meas.prodMk (measurable_const.prodMk hν'_meas))).aemeasurable ?_
      filter_upwards [hν'_ae_twoPoint] with ω' hω'
      rw [hω', kingmanStep_twoPointLaw hc0 hch]
    have hid_comp := (hid.trans hid_step).comp (measurable_twoPointLeftCoord c)
    have hcomp_id :
        (twoPointLeftCoord c ∘ fun ω' ↦ twoPointLaw c h (example1Step c h (β' ω') (X' ω'))) =
          fun ω' ↦ example1Step c h (β' ω') (X' ω') := by
      funext ω'; exact twoPointLeftCoord_twoPointLaw hch.ne _
    rw [hcomp_id] at hid_comp
    exact hid_comp
  · rintro ⟨Ω', mΩ', μ', hμ'_prob, β', X', hβ'_meas, hX'_meas,
      hβ'_law, hX'_law, hindep, hid⟩
    refine ⟨(measurable_twoPointLaw c h).comp hX_meas,
      Ω', mΩ', μ', hμ'_prob, β', fun ω' ↦ twoPointLaw c h (X' ω'),
      hβ'_meas, (measurable_twoPointLaw c h).comp hX'_meas, hβ'_law, ?_,
      hindep.comp measurable_id (measurable_twoPointLaw c h), ?_⟩
    · have h1 : (fun ω' ↦ twoPointLaw c h (X' ω')) = twoPointLaw c h ∘ X' := rfl
      rw [h1, ← Measure.map_map (measurable_twoPointLaw c h) hX'_meas, hX'_law, ← hmapX]
    · have hid_comp := hid.comp (measurable_twoPointLaw c h)
      have hcomp_step :
          (twoPointLaw c h ∘ fun ω' ↦ example1Step c h (β' ω') (X' ω')) =
            fun ω' ↦ kingmanStep (β' ω') (diracLaw c) (twoPointLaw c h (X' ω')) := by
        funext ω'; exact (kingmanStep_twoPointLaw hc0 hch (β' ω') (X' ω')).symm
      rw [hcomp_step] at hid_comp
      exact hid_comp

private lemma diracLaw_ne_zero_of_pos {c : Fitness} (hc0 : 0 < c) : diracLaw c ≠ diracLaw 0 := by
  intro h0
  have hsup := congrArg supSupport h0
  rw [supSupport_diracLaw, supSupport_diracLaw] at hsup
  exact hc0.ne' hsup

private lemma backwardSeq_dirac_self (b : ℕ → Fitness) (a : Fitness) (n j : ℕ) :
    backwardSeq b (diracLaw a) (diracLaw a) n j = diracLaw a := by
  by_cases h : j < n
  · rw [backwardSeq_of_lt _ _ _ h, backwardSeq_dirac_self b a n (j + 1)]
    apply ProbabilityMeasure.toMeasure_injective
    rw [coe_kingmanStep, sizeBiased_diracLaw, coe_diracLaw, ← add_smul,
      ← ENNReal.ofReal_add (unitInterval.one_sub_nonneg _) (unitInterval.nonneg _),
      sub_add_cancel, ENNReal.ofReal_one, one_smul]
  · rw [backwardSeq_of_ge _ _ _ (not_lt.mp h)]
termination_by n - j
decreasing_by omega

private lemma quenchedLimit_diracLaw_self (b : ℕ → Fitness) {c : Fitness} (hc0 : 0 < c)
    (hb : ∀ m, b (m + 1) < 1) (j : ℕ) :
    quenchedLimit b (diracLaw c) c j = diracLaw c := by
  apply ProbabilityMeasure.toMeasure_injective
  ext s hs
  have ht := quenchedLimit_tendsto_apply b (diracLaw c) c (diracLaw_ne_zero_of_pos hc0)
    (by rw [supSupport_diracLaw]) hb j hs
  simp_rw [backwardSeq_dirac_self] at ht
  exact tendsto_nhds_unique ht tendsto_const_nhds

private lemma backwardSeq_diracLaw_twoPoint_compl (b : ℕ → Fitness) {c h : Fitness}
    (hc0 : 0 < c) (hch : c < h) (n j : ℕ) :
    (backwardSeq b (diracLaw c) (diracLaw h) n j : Measure Fitness) ({c, h}ᶜ) = 0 := by
  by_cases hj : j < n
  · rw [backwardSeq_of_lt _ _ _ hj]
    have ih := backwardSeq_diracLaw_twoPoint_compl b hc0 hch n (j + 1)
    let u := backwardSeq b (diracLaw c) (diracLaw h) n (j + 1)
    change (kingmanStep (b (j + 1)) (diracLaw c) u : Measure Fitness) ({c, h}ᶜ) = 0
    have hu_eq : u = twoPointLaw c h (twoPointLeftCoord c u) :=
      eq_twoPointLaw_of_compl_eq_zero hch.ne ih
    rw [hu_eq, kingmanStep_twoPointLaw hc0 hch, twoPointLaw_apply_compl]
  · rw [backwardSeq_of_ge _ _ _ (not_lt.mp hj), coe_diracLaw,
      Measure.dirac_apply' _ ((measurableSet_singleton h).insert c).compl,
      Set.indicator_of_notMem (Set.notMem_compl_iff.mpr (by simp))]
termination_by n - j
decreasing_by omega

private lemma quenchedLimit_diracLaw_twoPoint (b : ℕ → Fitness) {c h : Fitness} (hc0 : 0 < c)
    (hch : c < h) (hb : ∀ m, b (m + 1) < 1) (j : ℕ) :
    quenchedLimit b (diracLaw c) h j =
      twoPointLaw c h (twoPointLeftCoord c (quenchedLimit b (diracLaw c) h j)) := by
  refine eq_twoPointLaw_of_compl_eq_zero hch.ne ?_
  have hcompl_meas : MeasurableSet ({c, h}ᶜ : Set Fitness) :=
    ((measurableSet_singleton h).insert c).compl
  have ht := quenchedLimit_tendsto_apply b (diracLaw c) h (diracLaw_ne_zero_of_pos hc0)
    (by rw [supSupport_diracLaw]; exact hch.le) hb j hcompl_meas
  simp_rw [backwardSeq_diracLaw_twoPoint_compl b hc0 hch] at ht
  exact tendsto_nhds_unique ht tendsto_const_nhds

private lemma example1_log_ratio_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {β : ℕ → Ω → Fitness}
    (hβ_lt : ∀ n ω, β n ω < 1) {c h : Fitness} (hc0 : 0 < c) :
    let Q := diracLaw c
    let C := Real.log ((h : ℝ) / meanFitness Q)
    let f_SQ := fun ω ↦ Real.log ((h : ℝ) * (1 - (β 1 ω : ℝ)) /
      meanFitness (randomQuenchedLimit β Q (supSupport Q) 0 ω))
    let f_ex := fun ω ↦ Real.log ((h : ℝ) * (1 - (β 1 ω : ℝ)) / (c : ℝ))
    upperBoundedExpectation μ C f_SQ = upperBoundedExpectation μ C f_ex := by
  intro Q C f_SQ f_ex
  have hmean_Q : meanFitness Q = (c : ℝ) := meanFitness_diracLaw c
  have hf_eq : f_SQ = f_ex := by
    ext ω
    dsimp only [f_SQ, f_ex]
    rw [randomQuenchedLimit_def, supSupport_diracLaw,
      quenchedLimit_diracLaw_self (fun m ↦ β m ω) hc0 (fun m ↦ hβ_lt _ ω) 0, hmean_Q]
  rw [hf_eq]

private lemma ae_lt_one_of_twoPoint_cond {c h : Fitness} (hch : c < h)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → Fitness}
    (hX_lt : ∀ᵐ ω ∂μ, X ω < 1) :
    ∀ᵐ ω ∂μ, 0 < (twoPointLaw c h (X ω) : Measure Fitness) {h} := by
  filter_upwards [hX_lt] with ω hω
  rw [twoPointLaw_apply_right hch.ne, ENNReal.ofReal_pos, sub_pos]
  exact Subtype.coe_lt_coe.mpr hω

/-- `Example 1` (condensation criterion, `Section 3.3`): for `Q = \delta_c` with `0 < c < h < 1`,
there exists a solution `X : \Omega' \to [0, 1]` with `0 \le X < 1` a.s. (i.e., `\nu(\{h\}) > 0`
a.s.) to the two-point distributional equation if and only if
`\E[\ln(h(1 - \beta)/c)] > 0`. -/
theorem example1_condensation_iff.{u_1} {Ω : Type u_1} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {β : ℕ → Ω → Fitness} {ℒ : FitnessLaw}
    (hβ_meas : ∀ n, Measurable (β n)) (hβ_indep : iIndepFun β μ)
    (hβ_law : ∀ n, μ.map (β n) = (ℒ : Measure Fitness))
    (hβ_lt : ∀ n ω, β n ω < 1)
    {c h : Fitness} (hc0 : 0 < c) (hch : c < h) :
    (∃ (Ω₀ : Type u_1) (_ : MeasurableSpace Ω₀) (μ₀ : Measure Ω₀) (_ : IsProbabilityMeasure μ₀)
        (X : Ω₀ → Fitness),
        Measurable X ∧ (∀ᵐ ω₀ ∂μ₀, X ω₀ < 1) ∧
        (∃ (Ω' : Type u_1) (_ : MeasurableSpace Ω') (μ' : Measure Ω') (_ : IsProbabilityMeasure μ')
          (β' X' : Ω' → Fitness),
          Measurable β' ∧ Measurable X' ∧
          μ'.map β' = (ℒ : Measure Fitness) ∧
          μ'.map X' = μ₀.map X ∧
          IndepFun β' X' μ' ∧
          IdentDistrib X' (fun ω' ↦ example1Step c h (β' ω') (X' ω')) μ' μ')) ↔
      (0 : EReal) < upperBoundedExpectation μ (Real.log ((h : ℝ) / (c : ℝ)))
        (fun ω ↦ Real.log ((h : ℝ) * (1 - (β 1 ω : ℝ)) / (c : ℝ))) := by
  let Q := diracLaw c
  have hQ0 : Q ≠ diracLaw 0 := diracLaw_ne_zero_of_pos hc0
  have hSQ_lt : supSupport Q < h := by simpa [Q, supSupport_diracLaw] using hch
  have hQ_atom : (Q : Measure Fitness) {h} = 0 := by
    rw [coe_diracLaw, Measure.dirac_apply' _ (measurableSet_singleton h),
      Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hch.ne)]
  have hlog_eq := example1_log_ratio_eq (μ := μ) (β := β) hβ_lt hc0 (h := h)
  have hcond_iff :
      HasCondensation μ Q h (randomQuenchedLimit β Q h 0) ↔
        (0 : EReal) < upperBoundedExpectation μ (Real.log ((h : ℝ) / (c : ℝ)))
          (fun ω ↦ Real.log ((h : ℝ) * (1 - (β 1 ω : ℝ)) / (c : ℝ))) := by
    have hnc := not_hasCondensation_iff_of_gt_supSupport hβ_meas hβ_indep hβ_law hβ_lt Q hQ0 hSQ_lt
    dsimp only at hnc hlog_eq
    have hC_eq : Real.log ((h : ℝ) / (c : ℝ)) = Real.log ((h : ℝ) / meanFitness Q) := by
      rw [meanFitness_diracLaw]
    rw [hC_eq, ← hlog_eq, ← not_le, ← hnc, not_not]
  rw [← hcond_iff]
  constructor
  · rintro ⟨Ω₀, mΩ₀, μ₀, hμ₀_prob, X, hX_meas, hX_lt, hsol⟩
    have hinv : IsInvariantMeasure.{u_1, u_1} μ₀ ℒ Q (fun ω₀ ↦ twoPointLaw c h (X ω₀)) :=
      (example1_twoPoint_invariantMeasure_iff hc0 hch hX_meas).mpr hsol
    have hsupp_ae : ∀ᵐ ω₀ ∂μ₀, supSupport (twoPointLaw c h (X ω₀)) = h := by
      filter_upwards [hX_lt] with ω₀ hω₀
      exact supSupport_twoPointLaw_of_lt hch hω₀
    have hid := identDistrib_quenchedLimit_of_supSupport_ae_eq hβ_meas hβ_indep hβ_law hβ_lt
      hQ0 hSQ_lt.le hinv hsupp_ae
    have hI_pos : ∀ᵐ ω ∂μ, 0 < (randomQuenchedLimit β Q h 0 ω : Measure Fitness) {h} := by
      let B : Set FitnessLaw := {u : FitnessLaw | 0 < (u : Measure Fitness) {h}}
      have hB : MeasurableSet B :=
        measurableSet_lt measurable_const
          (ProbabilityMeasure.measurable_iff_forall_measurableSet_apply.mp measurable_id
            {h} (measurableSet_singleton h))
      have hpos₀ : μ₀ ((fun ω₀ ↦ twoPointLaw c h (X ω₀)) ⁻¹' B) = 1 := by
        rw [← prob_compl_eq_zero_iff (hinv.1 hB)]
        exact ae_iff.mp (ae_lt_one_of_twoPoint_cond hch hX_lt)
      have hpos_lim : μ ((randomQuenchedLimit β Q h 0) ⁻¹' B) = 1 := by
        rw [← hid.measure_mem_eq hB]; exact hpos₀
      rw [ae_iff]
      have hcomp : {ω | ¬ 0 < (randomQuenchedLimit β Q h 0 ω : Measure Fitness) {h}} =
          ((randomQuenchedLimit β Q h 0) ⁻¹' B)ᶜ := rfl
      rw [hcomp, prob_compl_eq_zero_iff ((measurable_randomQuenchedLimit hβ_meas Q h 0) hB)]
      exact hpos_lim
    exact ⟨hQ_atom, hI_pos⟩
  · rintro ⟨_, hI_pos⟩
    let X : Ω → Fitness := fun ω ↦ twoPointLeftCoord c (randomQuenchedLimit β Q h 0 ω)
    have hX_meas : Measurable X :=
      (measurable_twoPointLeftCoord c).comp (measurable_randomQuenchedLimit hβ_meas Q h 0)
    have hI_eq : ∀ ω, randomQuenchedLimit β Q h 0 ω = twoPointLaw c h (X ω) := fun ω ↦ by
      dsimp only [X, randomQuenchedLimit_def]
      exact quenchedLimit_diracLaw_twoPoint (fun m ↦ β m ω) hc0 hch (fun m ↦ hβ_lt _ ω) 0
    have hX_lt : ∀ᵐ ω ∂μ, X ω < 1 := by
      filter_upwards [hI_pos] with ω hω
      rw [hI_eq ω, twoPointLaw_apply_right hch.ne, ENNReal.ofReal_pos, sub_pos] at hω
      exact Subtype.coe_lt_coe.mp hω
    have hinv_I : IsInvariantMeasure.{u_1, u_1} μ ℒ Q (fun ω ↦ twoPointLaw c h (X ω)) := by
      have hinv₀ := randomQuenchedLimit_isInvariantMeasure hβ_meas hβ_indep hβ_law hβ_lt Q hQ0
        hSQ_lt.le
      have hfun_eq : randomQuenchedLimit β Q h 0 = fun ω ↦ twoPointLaw c h (X ω) :=
        funext hI_eq
      rw [← hfun_eq]
      exact hinv₀
    exact ⟨Ω, inferInstance, μ, inferInstance, X, hX_meas, hX_lt,
      (example1_twoPoint_invariantMeasure_iff hc0 hch hX_meas).mp hinv_I⟩

/-- `Example 1` (uniqueness of conditional solution, `Section 3.3`): any two solutions `X₁, X₂`
with `X₁ < 1` a.s. and `X₂ < 1` a.s. to the two-point distributional equation for `Q = \delta_c`
(`0 < c < h < 1`) have the same distribution. -/
theorem example1_unique_law.{u_1, u_2, u_3, u_4, u_5}
    {Ω : Type u_3} {Ω₁ : Type u_4} {Ω₂ : Type u_5}
    [MeasurableSpace Ω] [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {μ₁ : Measure Ω₁} [IsProbabilityMeasure μ₁]
    {μ₂ : Measure Ω₂} [IsProbabilityMeasure μ₂]
    {β : ℕ → Ω → Fitness} {ℒ : FitnessLaw}
    (hβ_meas : ∀ n, Measurable (β n)) (hβ_indep : iIndepFun β μ)
    (hβ_law : ∀ n, μ.map (β n) = (ℒ : Measure Fitness))
    (hβ_lt : ∀ n ω, β n ω < 1)
    {c h : Fitness} (hc0 : 0 < c) (hch : c < h)
    {X₁ : Ω₁ → Fitness} {X₂ : Ω₂ → Fitness}
    (hX₁_meas : Measurable X₁) (hX₂_meas : Measurable X₂)
    (hX₁_lt : ∀ᵐ ω₁ ∂μ₁, X₁ ω₁ < 1) (hX₂_lt : ∀ᵐ ω₂ ∂μ₂, X₂ ω₂ < 1)
    (hsol₁ : ∃ (Ω' : Type u_1) (_ : MeasurableSpace Ω') (μ' : Measure Ω')
        (_ : IsProbabilityMeasure μ') (β' X' : Ω' → Fitness),
        Measurable β' ∧ Measurable X' ∧ μ'.map β' = (ℒ : Measure Fitness) ∧
        μ'.map X' = μ₁.map X₁ ∧ IndepFun β' X' μ' ∧
        IdentDistrib X' (fun ω' ↦ example1Step c h (β' ω') (X' ω')) μ' μ')
    (hsol₂ : ∃ (Ω' : Type u_2) (_ : MeasurableSpace Ω') (μ' : Measure Ω')
        (_ : IsProbabilityMeasure μ') (β' X' : Ω' → Fitness),
        Measurable β' ∧ Measurable X' ∧ μ'.map β' = (ℒ : Measure Fitness) ∧
        μ'.map X' = μ₂.map X₂ ∧ IndepFun β' X' μ' ∧
        IdentDistrib X' (fun ω' ↦ example1Step c h (β' ω') (X' ω')) μ' μ') :
    IdentDistrib X₁ X₂ μ₁ μ₂ := by
  let Q := diracLaw c
  have hQ0 : Q ≠ diracLaw 0 := diracLaw_ne_zero_of_pos hc0
  have hQh : supSupport Q ≤ h := by rw [supSupport_diracLaw]; exact hch.le
  have hinv₁ : IsInvariantMeasure.{u_4, u_1} μ₁ ℒ Q (fun ω₁ ↦ twoPointLaw c h (X₁ ω₁)) :=
    (example1_twoPoint_invariantMeasure_iff hc0 hch hX₁_meas).mpr hsol₁
  have hinv₂ : IsInvariantMeasure.{u_5, u_2} μ₂ ℒ Q (fun ω₂ ↦ twoPointLaw c h (X₂ ω₂)) :=
    (example1_twoPoint_invariantMeasure_iff hc0 hch hX₂_meas).mpr hsol₂
  have hsupp₁ : ∀ᵐ ω₁ ∂μ₁, supSupport (twoPointLaw c h (X₁ ω₁)) = h :=
    hX₁_lt.mono fun ω₁ hω₁ ↦ supSupport_twoPointLaw_of_lt hch hω₁
  have hsupp₂ : ∀ᵐ ω₂ ∂μ₂, supSupport (twoPointLaw c h (X₂ ω₂)) = h :=
    hX₂_lt.mono fun ω₂ hω₂ ↦ supSupport_twoPointLaw_of_lt hch hω₂
  have hid₁ := identDistrib_quenchedLimit_of_supSupport_ae_eq hβ_meas hβ_indep hβ_law hβ_lt
    hQ0 hQh hinv₁ hsupp₁
  have hid₂ := identDistrib_quenchedLimit_of_supSupport_ae_eq hβ_meas hβ_indep hβ_law hβ_lt
    hQ0 hQh hinv₂ hsupp₂
  have hid_law := hid₁.trans hid₂.symm
  have hid_coord := hid_law.comp (measurable_twoPointLeftCoord c)
  have hcomp₁ : (twoPointLeftCoord c ∘ fun ω₁ ↦ twoPointLaw c h (X₁ ω₁)) = X₁ :=
    funext fun ω₁ ↦ twoPointLeftCoord_twoPointLaw hch.ne (X₁ ω₁)
  have hcomp₂ : (twoPointLeftCoord c ∘ fun ω₂ ↦ twoPointLaw c h (X₂ ω₂)) = X₂ :=
    funext fun ω₂ ↦ twoPointLeftCoord_twoPointLaw hch.ne (X₂ ω₂)
  rwa [hcomp₁, hcomp₂] at hid_coord

end Papers.arxiv_2001_07033
